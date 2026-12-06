"""Export high-precision interval endpoints to JSON binary64 numbers."""
import math


def outward_bounds(interval):
    """Enclose both high-precision endpoints after conversion to binary64."""
    return [
        math.nextafter(float(interval.a), -math.inf),
        math.nextafter(float(interval.b), math.inf),
    ]
