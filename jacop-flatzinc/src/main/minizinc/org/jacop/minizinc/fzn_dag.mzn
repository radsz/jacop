include "jacop_graph.mzn";

predicate fzn_dag(array [int] of int: from, array [int] of int: to, array [int] of var bool: ns, array [int] of var bool: es) =
  % the minimum of an empty index set is undefined, and a graph without nodes (and so without
  % edges) is a DAG, as in the standard decomposition
  if length(ns) = 0 then
    true
  else
    % in the standard decomposition a selected edge selects its head (distance 1 or more) but not
    % its tail (distance 0); Dag selects both, so it gets a node that is selected or the tail of a
    % selected edge, which then has no selected edge into it
    let {
      array [int] of var bool: tails = array1d(index_set(ns),
        [ns[n] \/ exists (e in index_set(es) where from[e] = n) (es[e]) | n in index_set(ns)]);
    } in forall (e in index_set(es)) (es[e] -> ns[to[e]]) /\
      jacop_dag(from, to, tails, es, min(index_set(ns)))
  endif;
