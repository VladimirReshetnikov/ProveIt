"""Pure-Python exact arithmetic backends for rectangular and polynomial products."""


def schoolbook_product(left, right):
    """Multiply two compatible nonempty rectangular matrices."""
    width = len(right[0])
    result = [[0] * width for _ in left]
    for i, row in enumerate(left):
        for j, scalar in enumerate(row):
            if scalar:
                for col, value in enumerate(right[j]):
                    result[i][col] += scalar * value
    return result


def _combine(a, b, subtract=False):
    if subtract:
        return [[x - y for x, y in zip(u, v)] for u, v in zip(a, b)]
    return [[x + y for x, y in zip(u, v)] for u, v in zip(a, b)]


def _quadrants(mat):
    h = len(mat) // 2
    return ([row[:h] for row in mat[:h]], [row[h:] for row in mat[:h]],
            [row[:h] for row in mat[h:]], [row[h:] for row in mat[h:]])


def _strassen(a, b, threshold):
    if len(a) <= threshold:
        return schoolbook_product(a, b)
    a11, a12, a21, a22 = _quadrants(a)
    b11, b12, b21, b22 = _quadrants(b)
    p1 = _strassen(_combine(a11, a22), _combine(b11, b22), threshold)
    p2 = _strassen(_combine(a21, a22), b11, threshold)
    p3 = _strassen(a11, _combine(b12, b22, True), threshold)
    p4 = _strassen(a22, _combine(b21, b11, True), threshold)
    p5 = _strassen(_combine(a11, a12), b22, threshold)
    p6 = _strassen(_combine(a21, a11, True), _combine(b11, b12), threshold)
    p7 = _strassen(_combine(a12, a22, True), _combine(b21, b22), threshold)
    c11 = _combine(_combine(_combine(p1, p4), p5, True), p7)
    c12 = _combine(p3, p5)
    c21 = _combine(p2, p4)
    c22 = _combine(_combine(_combine(p1, p2, True), p3), p6)
    return [u + v for u, v in zip(c11, c12)] + [u + v for u, v in zip(c21, c22)]


def _tile(matrix, row, col, size):
    result = [[0] * size for _ in range(size)]
    for i, source in enumerate(matrix[row:row+size]):
        cells = source[col:col+size]
        result[i][:len(cells)] = cells
    return result


def tiled_strassen(left, right, threshold=32):
    """Dyadic square tiles keep the cost sensitive to the narrow dimension."""
    rows, inner, cols = len(left), len(right), len(right[0])
    narrow = min(rows, inner, cols)
    if narrow <= threshold:
        return schoolbook_product(left, right)
    size = 1 << (narrow - 1).bit_length()
    result = [[0] * cols for _ in range(rows)]
    for i in range(0, rows, size):
        for j in range(0, cols, size):
            for h in range(0, inner, size):
                a = _tile(left, i, h, size)
                b = _tile(right, h, j, size)
                partial = _strassen(a, b, threshold)
                for u in range(min(size, rows - i)):
                    for v in range(min(size, cols - j)):
                        result[i+u][j+v] += partial[u][v]
    return result


def schoolbook_convolution(left, right):
    """Truncate to the common input precision."""
    width = len(left)
    result = [0] * width
    for i, x in enumerate(left):
        if x:
            for j in range(width - i):
                result[i+j] += x * right[j]
    return result


def _karatsuba(left, right, threshold):
    n = len(left)
    out = [0] * (2*n - 1)
    if n <= threshold:
        for i, x in enumerate(left):
            for j, y in enumerate(right):
                out[i+j] += x*y
        return out
    h = n // 2
    a, b = left[:h], left[h:]
    c, d = right[:h], right[h:]
    low = _karatsuba(a, c, threshold)
    high = _karatsuba(b, d, threshold)
    mix = _karatsuba([x+y for x, y in zip(a, b)],
                     [x+y for x, y in zip(c, d)], threshold)
    for i in range(len(low)):
        out[i] += low[i]
        out[i+h] += mix[i] - low[i] - high[i]
        out[i+2*h] += high[i]
    return out


def karatsuba_convolution(left, right, threshold=32):
    """Return left*right modulo z^width on equally sized coefficient rows."""
    width = len(left)
    if width <= threshold:
        return schoolbook_convolution(left, right)
    n = 1 << (width - 1).bit_length()
    padding = [0] * (n-width)
    return _karatsuba(left + padding, right + padding, threshold)[:width]
