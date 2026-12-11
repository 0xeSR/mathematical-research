"""Check the rational bounds and exact finite examples in the accompanying proof."""

from fractions import Fraction
from itertools import combinations, product
from math import prod


def components(vertex_count, edges):
    parent = list(range(vertex_count))

    def root(vertex):
        while parent[vertex] != vertex:
            vertex = parent[vertex]
        return vertex

    count = vertex_count
    for left, right in edges:
        left, right = root(left), root(right)
        if left != right:
            parent[left] = right
            count -= 1
    return count


def subset_counts(vertex_count, edges):
    """Read T(2,0), T(0,2), and T(1,1) directly from the rank-subset sum."""
    assert components(vertex_count, edges) == 1
    a = c = t = 0
    for size in range(len(edges) + 1):
        for chosen in combinations(edges, size):
            component_count = components(vertex_count, chosen)
            rank = vertex_count - component_count
            a += (-1) ** (size - rank)
            c += (-1) ** (component_count - 1)
            t += component_count == 1 and size == vertex_count - 1
    return a, c, t


def orientation_counts(vertex_count, edges):
    """Enumerate and test the directed edge sets without the Tutte polynomial."""
    acyclic = strong = 0
    for reversals in product((False, True), repeat=len(edges)):
        reachable = [0] * vertex_count
        for (tail, head), reverse in zip(edges, reversals):
            if reverse:
                tail, head = head, tail
            reachable[tail] |= 1 << head
        for pivot in range(vertex_count):
            for start in range(vertex_count):
                if reachable[start] & (1 << pivot):
                    reachable[start] |= reachable[pivot]
        acyclic += all(reachable[node] & (1 << node) == 0 for node in range(vertex_count))
        full = (1 << vertex_count) - 1
        strong += all(reachable[node] | (1 << node) == full for node in range(vertex_count))
    return acyclic, strong


def spanning_trees(vertex_count, edges):
    """Compute a Laplacian cofactor by fraction-free elimination."""
    size = vertex_count - 1
    if size == 0:
        return 1

    cofactor = [[0] * size for _ in range(size)]
    for left, right in edges:
        if left < size:
            cofactor[left][left] += 1
        if right < size:
            cofactor[right][right] += 1
        if left < size and right < size:
            cofactor[left][right] -= 1
            cofactor[right][left] -= 1

    previous = 1
    for index in range(size - 1):
        pivot = cofactor[index][index]
        assert pivot > 0
        for row in range(index + 1, size):
            for column in range(index + 1, size):
                numerator = pivot * cofactor[row][column] - cofactor[row][index] * cofactor[index][column]
                quotient, remainder = divmod(numerator, previous)
                assert remainder == 0
                cofactor[row][column] = quotient
        previous = pivot
    return cofactor[-1][-1]


def grid(rows, columns):
    edges = []
    for row in range(rows):
        for column in range(columns):
            here = row * columns + column
            if row + 1 < rows:
                edges.append((here, here + columns))
            if column + 1 < columns:
                edges.append((here, here + 1))
    return edges


def grid_dual(rows, columns):
    face_rows, face_columns = rows - 1, columns - 1
    exterior = face_rows * face_columns
    edges = grid(face_rows, face_columns)
    for row in range(face_rows):
        for column in range(face_columns):
            cell = row * face_columns + column
            boundary_count = (row == 0) + (column == 0)
            boundary_count += (row == face_rows - 1) + (column == face_columns - 1)
            edges.extend([(cell, exterior)] * boundary_count)
    return exterior + 1, edges


def verify_constants():
    q = Fraction(13, 4)
    sqrt2_lower, sqrt2_upper = Fraction(707, 500), Fraction(283, 200)
    assert sqrt2_lower**2 < 2 < sqrt2_upper**2

    cosine_lowers = (Fraction(923, 1000), Fraction(19, 50), -Fraction(48, 125), -Fraction(37, 40))
    exponential_uppers = (Fraction(37, 25), Fraction(29, 10), Fraction(91, 20), Fraction(142, 25))
    assert cosine_lowers[0]**2 < (2 + sqrt2_lower) / 4 < (2 + sqrt2_upper) / 4 < cosine_lowers[3]**2
    assert cosine_lowers[1]**2 < (2 - sqrt2_upper) / 4 < (2 - sqrt2_lower) / 4 < cosine_lowers[2]**2
    for cosine_lower, upper in zip(cosine_lowers, exponential_uppers):
        assert 2 - cosine_lower < (upper + 1 / upper) / 2
    assert prod(exponential_uppers) < q**4

    # Independent upper bound for the same integral, using the Catalan series.
    pi_lower = 16 * (Fraction(1, 5) - Fraction(1, 3 * 5**3)) - Fraction(4, 239)
    catalan_upper = sum((-1)**k * Fraction(1, (2*k+1)**2) for k in range(5))
    log_argument = (q - 1) / (q + 1)
    log_lower = 2 * sum(log_argument**(2*k+1) / (2*k+1) for k in range(4))
    assert pi_lower > Fraction(157, 50)
    assert 4 * catalan_upper / Fraction(157, 50) < Fraction(47, 40) < log_lower

    boundary = Fraction(29, 5)
    assert 3 + 2 * sqrt2_lower > boundary
    assert 32 * boundary**3 > q**6 and 4 * boundary > q**2
    assert 3456 * boundary**5 > q**14 and 24 * boundary > q**4
    assert 96 * q > 14**2 and 6 * q > 14
    assert 6 * Fraction(1, 6) == 1
    assert Fraction(1, 6) + Fraction(9, 20) + Fraction(3, 8) == Fraction(119, 120)
    assert 10 == 9 * Fraction(10, 9) and Fraction(9, 8) >= Fraction(10, 9)
    print("Exact rational constants: passed")


def verify_grids():
    q = Fraction(13, 4)
    finite_checks = 0
    for rows in range(2, 11):
        for columns in range(2, rows + 1):
            edges = grid(rows, columns)
            tree_count = spanning_trees(rows * columns, edges)
            total = rows + columns
            weakened_tree_bound_squared = q**(2 * rows * columns) / (rows * Fraction(29, 5)**(total - 1))
            a_lower = 2**(total - 2) * q**((rows - 1) * (columns - 1))
            assert tree_count**2 < weakened_tree_bound_squared
            assert tree_count < a_lower
            if columns == 2:
                c_lower = 2 * 3**(rows - 2)
            else:
                c_lower = 2 * 3**(total - 4) * 4**(total - 5) * q**((rows - 3) * (columns - 3))
            assert tree_count**2 < a_lower * c_lower
            finite_checks += 1

            if len(edges) <= 17:
                acyclic, cyclic, trees = subset_counts(rows * columns, edges)
                assert orientation_counts(rows * columns, edges) == (acyclic, cyclic)
                assert trees == tree_count
                dual_vertices, dual_edges = grid_dual(rows, columns)
                dual_acyclic, dual_cyclic = orientation_counts(dual_vertices, dual_edges)
                assert (dual_acyclic, dual_cyclic) == (cyclic, acyclic)
                assert spanning_trees(dual_vertices, dual_edges) == trees
                assert acyclic >= a_lower and cyclic >= c_lower
                assert acyclic > trees and acyclic * cyclic > trees**2
                print(f"{rows} by {columns}: alpha={acyclic}, alpha*={cyclic}, tau={trees}")
    print(f"Exact rectangular grid checks: {finite_checks} sizes")


def verify_star_replacement():
    exterior_examples = [
        (1, [], (0, 0, 0)),
        (2, [(0, 1)] * 2, (0, 0, 1)),
        (3, [(0, 1), (1, 2), (0, 2)], (0, 1, 2)),
        (3, [(0, 1)] * 2 + [(1, 2)] * 2, (0, 1, 2)),
        (4, [(0, 1), (1, 2), (2, 3), (0, 3)], (0, 1, 2)),
        (4, list(combinations(range(4), 2)), (0, 1, 2)),
    ]
    for n, outside, terminals in exterior_examples:
        a0, c0, t0 = subset_counts(n, outside)
        pair_counts = [
            subset_counts(n + 1, outside + [(n, terminals[i]), (n, terminals[j])])
            for i, j in combinations(range(3), 2)
        ]
        sum_a, sum_c, sum_t = (sum(values) for values in zip(*pair_counts))
        star_edges = [(n, vertex) for vertex in terminals]
        a_star, c_star, t_star = subset_counts(n + 1, outside + star_edges)

        subdivided_edges = outside[:]
        for index, terminal in enumerate(terminals):
            middle = n + 1 + index
            subdivided_edges.extend([(n, middle), (middle, terminal)])
        a, c, t = subset_counts(n + 4, subdivided_edges)

        assert t == 3*t0 + sum_t + t_star == spanning_trees(n + 4, subdivided_edges)
        assert a == 32*a0 + 2*sum_a + a_star
        assert c == c_star and c_star >= sum_c and c_star >= 6*c0
        assert a >= 10*a0 + Fraction(5, 2)*sum_a + 3*a_star
        assert c >= c0 + Fraction(9, 20)*sum_c + Fraction(3, 8)*c_star
        for smaller_a, smaller_c, smaller_t in [(a0, c0, t0), (a_star, c_star, t_star), *pair_counts]:
            assert smaller_a * smaller_c >= smaller_t**2
        assert all(pair_a <= 4 * a0 for pair_a, _, _ in pair_counts)
        assert a_star <= 8 * a0
        assert 9 * a * c >= 10 * t**2 and a * c > t**2
        assert orientation_counts(n + 4, subdivided_edges) == (a, c)
    print(f"Exact three-branch replacement checks: {len(exterior_examples)} exteriors")


if __name__ == "__main__":
    verify_constants()
    verify_grids()
    verify_star_replacement()
