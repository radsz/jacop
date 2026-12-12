include "jacop_graph.mzn";

predicate fzn_dag(array [int] of int: from, array [int] of int: to, array [int] of var bool: ns, array [int] of var bool: es) =
  % the minimum of an empty index set is undefined, and a graph without nodes (and so without
  % edges) is a DAG, as in the standard decomposition
  if length(ns) = 0 then
    true
  else
    jacop_dag(from, to, ns, es, min(index_set(ns)))
  endif;
