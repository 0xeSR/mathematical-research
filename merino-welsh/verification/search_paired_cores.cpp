#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <numeric>
#include <vector>

using Integer = std::int64_t;
using WideInteger = __int128_t;
using Graph = std::vector<std::array<int, 2>>;
using Values = std::array<Integer, 3>;

int root(std::array<int, 7>& parents, int vertex) {
    while (parents[vertex] != vertex) vertex = parents[vertex];
    return vertex;
}

int rank_of(int vertex_count, const Graph& edges, unsigned int mask) {
    std::array<int, 7> parents{0, 1, 2, 3, 4, 5, 6};
    int rank = 0;
    while (mask) {
        const int bit = __builtin_ctz(mask);
        mask &= mask - 1;
        const int left = root(parents, edges[bit][0]);
        const int right = root(parents, edges[bit][1]);
        if (left != right) {
            parents[left] = right;
            ++rank;
            if (rank == vertex_count - 1) return rank;
        }
    }
    return rank;
}

std::vector<Values> decorated_values(int vertex_count, const Graph& edges) {
    const unsigned int count = 1u << edges.size();
    std::vector<Values> values(count);
    for (unsigned int subset = 0; subset < count; ++subset) {
        const int rank = rank_of(vertex_count, edges, subset);
        values[subset] = {
            (__builtin_popcount(subset) - rank) % 2 ? -1 : 1,
            (vertex_count - 1 - rank) % 2 ? -1 : 1,
            rank == vertex_count - 1 && __builtin_popcount(subset) == rank ? 1 : 0
        };
    }
    for (unsigned int step = 1; step < count; step <<= 1) {
        for (unsigned int start = 0; start < count; start += 2 * step) {
            for (unsigned int index = start; index < start + step; ++index) {
                const Values out = values[index];
                const Values in = values[index + step];
                values[index] = {out[0] + in[0], out[1] + 3 * in[1], out[2] + 2 * in[2]};
                values[index + step] = {3 * out[0] + in[0], out[1] + in[1], 2 * out[2] + in[2]};
            }
        }
    }
    return values;
}

WideInteger orientation_product(Values values) {
    return static_cast<WideInteger>(values[0]) * values[1];
}

WideInteger tree_square(Values values) {
    return static_cast<WideInteger>(values[2]) * values[2];
}

bool smaller_ratio(Values left, Values right) {
    // All counts here are below 2^30 for the exhaustive 6-vertex run.
    return orientation_product(left) * tree_square(right) < orientation_product(right) * tree_square(left);
}

bool all_local_ratios_higher(const std::vector<Values>& values, unsigned int mask, bool require_flip) {
    const Values current = values[mask];
    for (unsigned int bit = 1; bit < values.size(); bit <<= 1) {
        const Values parallel = values[mask & ~bit];
        const Values series = values[mask | bit];
        if (require_flip && smaller_ratio(values[mask ^ bit], current)) return false;
        const Values deletion{
            (series[0] - parallel[0]) / 2,
            (3 * series[1] - parallel[1]) / 2,
            (2 * series[2] - parallel[2]) / 3
        };
        const Values contraction{
            (3 * parallel[0] - series[0]) / 2,
            (parallel[1] - series[1]) / 2,
            (2 * parallel[2] - series[2]) / 3
        };
        const Values single{deletion[0] + contraction[0], deletion[1] + contraction[1], deletion[2] + contraction[2]};
        if (!smaller_ratio(current, deletion) || !smaller_ratio(current, contraction) ||
            !smaller_ratio(current, single)) return false;
    }
    return true;
}

void print_graph(int n, const Graph& graph, unsigned int mask, Values triple) {
    std::cout << n << " vertices";
    for (unsigned int e = 0; e < graph.size(); ++e) {
        std::cout << ' ' << graph[e][0] << '-' << graph[e][1] << (mask & (1u << e) ? 'S' : 'P');
    }
    std::cout << " gives (" << triple[0] << ',' << triple[1] << ',' << triple[2] << ")\n";
}

int main() {
    for (int n = 3; n <= 6; ++n) {
        Graph complete;
        for (int left = 0; left < n; ++left) {
            for (int right = left + 1; right < n; ++right) complete.push_back({left, right});
        }

        Integer cores = 0, cases = 0, counterexamples = 0, local = 0, local_with_flip = 0;
        Values best{100, 100, 1};
        Values best_local{100, 100, 1};
        Graph best_graph, best_local_graph;
        unsigned int best_mask = 0, best_local_mask = 0;
        for (unsigned int chosen = 1; chosen < (1u << complete.size()); ++chosen) {
            Graph edges;
            for (unsigned int e = 0; e < complete.size(); ++e) {
                if (chosen & (1u << e)) edges.push_back(complete[e]);
            }
            // Exhaust just simple 3-edge-connected cores. This is a search region only.
            bool qualifies = true;
            for (unsigned int cut = 1; cut < (1u << (n - 1)); ++cut) {
                int crossing = 0;
                for (auto [u, v] : edges) crossing += ((cut >> u) ^ (cut >> v)) & 1u;
                if (crossing < 3) {
                    qualifies = false;
                    break;
                }
            }
            if (!qualifies) continue;
            ++cores;
            const std::vector<Values> values = decorated_values(n, edges);
            for (unsigned int mask = 0; mask < values.size(); ++mask) {
                ++cases;
                const Values current = values[mask];
                if (orientation_product(current) < tree_square(current)) {
                    ++counterexamples;
                    print_graph(n, edges, mask, current);
                }
                if (smaller_ratio(current, best)) {
                    best = current;
                    best_graph = edges;
                    best_mask = mask;
                }
                if (all_local_ratios_higher(values, mask, false)) {
                    ++local;
                    if (all_local_ratios_higher(values, mask, true)) {
                        ++local_with_flip;
                        if (smaller_ratio(current, best_local)) {
                            best_local = current;
                            best_local_graph = edges;
                            best_local_mask = mask;
                        }
                    }
                }
            }
        }
        std::cout << "n=" << n << " cores=" << cores << " assignments=" << cases
                  << " MW violations=" << counterexamples << " local minima=" << local
                  << " including flips=" << local_with_flip << '\n';
        if (cases) print_graph(n, best_graph, best_mask, best);
        if (local_with_flip) print_graph(n, best_local_graph, best_local_mask, best_local);
    }
}
