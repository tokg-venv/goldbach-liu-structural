r/h 文件说明
 xn_core.py  论文归一化 T_N 离散化（两条边界线、|ds| 测度、(1+s)(1+zbar) 权重、g_chi 论文口径 g_prim+e_chi）
 xn_run.py   构造实例、打印 delta_N / ||T_N|| / R_N / X_N 实零点(闭式)，存 M_*.npz
 xn_scan2.py 不经过特征值分解，直接 LU 取 det 符号扫 X_N(q)=det(I-4delta^-2 q(1-q)M^2) 的零点（实 q 轴+临界线）
 report.md   结论报告
 已作废删除：xn_scan.py / xn_zeros.py（曾用 log|det| 判符号，逻辑错误）
