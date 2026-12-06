"""Lossless dyadic storage for the three Section 7 windows.

Export archived NumPy arrays with
    python3 n0/window_data.py --output-dir lean/paper/data n0/pair_*.npz
The payload contains only the modulus and the four nodal vectors. Integers
are little-endian. Each vector has a shared power-of-two denominator and a
fixed word width; its unsigned words are biased so that numerical order is
the same as word order.
"""
import argparse
from pathlib import Path
from struct import Struct


HEADER = Struct('<8sQQQ')
MAGIC = b'GBNODES1'
KEYS = ('nodes_bn', 'c', 'un', 'd')


def scaled_integers(vector, precision):
    import numpy as np

    if vector.ndim != 1 or vector.dtype != np.float64:
        raise ValueError('expected a one-dimensional binary64 array')
    integers = []
    for value in vector:
        num, den = float(value).as_integer_ratio()
        shift = precision - (den.bit_length()-1)
        if shift < 0:
            raise ValueError('input is not exactly representable at this precision')
        integers.append(num << shift)
    return integers


def read_windows(path, precision):
    if path.suffix == '.npz':
        import numpy as np

        with np.load(path, allow_pickle=False) as z:
            return int(z['N']), [scaled_integers(z[k],precision) for k in KEYS]
    with path.open('rb') as stream:
        magic,n,nf,ng = HEADER.unpack(stream.read(HEADER.size))
        if magic != MAGIC or min(nf,ng) < 2:
            raise ValueError('invalid window header')
        vectors = []
        for length in (nf,nf,ng,ng):
            width, bits = stream.read(2)
            if not 1 <= width <= 16 or bits > precision:
                raise ValueError('invalid window encoding')
            size = width*length
            data = stream.read(size)
            if len(data) != size:
                raise ValueError('truncated window array')
            bias = 1 << (8*width-1)
            shift = precision-bits
            vectors.append([(int.from_bytes(data[i:i+width], 'little')-bias) << shift
                            for i in range(0,size,width)])
        if stream.read(1):
            raise ValueError('trailing window data')
    return n, vectors


def pack(path, directory):
    precision = 96
    n, vectors = read_windows(path,precision)
    xf,vf,xg,vg = vectors
    if len(xf) != len(vf) or len(xg) != len(vg):
        raise ValueError('mismatching coordinate and coefficient counts')
    target = directory / f'window_{n}.gbw'
    with target.open('wb') as stream:
        stream.write(HEADER.pack(MAGIC,n,len(xf),len(xg)))
        for vector in vectors:
            drop = min((abs(x) & -abs(x)).bit_length()-1 for x in vector if x) if any(vector) else precision
            drop = min(drop,precision)
            values = [x >> drop for x in vector]
            bits = max(max(values).bit_length(), (~min(values)).bit_length())+1
            width = max(1,(bits+7)//8)
            bias = 1 << (8*width-1)
            stream.write(bytes((width,precision-drop)))
            stream.write(b''.join((x+bias).to_bytes(width,'little') for x in values))
    if read_windows(target,precision) != (n,vectors):
        raise ArithmeticError(f'{target} failed the lossless round-trip check')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output-dir', type=Path, required=True)
    parser.add_argument('archives', type=Path, nargs='+')
    args = parser.parse_args()
    args.output_dir.mkdir(parents=True,exist_ok=True)
    for archive in args.archives:
        pack(archive,args.output_dir)
