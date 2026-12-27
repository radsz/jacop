%-----------------------------------------------------------------------------%
% Reified mdd_nondet: b holds iff some path from the root (node 1) to the true
% node (0) takes, at every level i, an edge whose label holds x[i]. The
% standard predicate posts bn[0] and the existence of a used edge into node 0
% outside the equivalence, so it also forced x onto an accepted path when b is
% false: b <-> mdd_nondet([x], 1, [1], 1, [1], [{1}], [0]) had x = 1 only.
% Here reach[n] is defined from the edges into n (the nodes are layered).
%-----------------------------------------------------------------------------%
predicate fzn_mdd_nondet_reif(array[int] of var int: x, int: N, array[int] of int: level,
                              int: E, array[int] of int: from,
                              array[int] of set of int: label, array[int] of int: to,
                              var bool: b) =
    let {
      array[1..length(x)] of var int: xs = array1d(x);
      array[1..N] of var bool: reach;
      constraint reach[1];
      constraint forall (n in 2..N) (
          reach[n] <-> exists (e in index_set(to) where to[e] = n)
                         (reach[from[e]] /\ xs[level[from[e]]] in label[e]));
    } in
    b <-> exists (e in index_set(to) where to[e] = 0)
            (reach[from[e]] /\ xs[level[from[e]]] in label[e]);
