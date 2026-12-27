include "all_different.mzn";

% as fzn_graph_isomorphism: the pattern nodes are numbered from min(index_set(pattern_graph)) and
% the target nodes from min(index_set(target_graph)); match, pattern_type and target_type are read
% by position, so match[k], the k-th of match, is the image of the k-th pattern node whatever the
% index sets (graph_isomorphism checks only their lengths)
predicate fzn_graph_isomorphism_decomposed(array[int] of set of int: target_graph, array[int] of set of int: pattern_graph,
                                       array[int] of int: target_type, array[int] of int: pattern_type,
                                       array[int] of var int: match) =
   let {
      int: mb = if length(match) = 0 then 1 else min(index_set(match)) endif,
      int: pb = if length(pattern_graph) = 0 then 1 else min(index_set(pattern_graph)) endif,
      int: pt = if length(pattern_type) = 0 then 1 else min(index_set(pattern_type)) endif,
      int: tb = if length(target_graph) = 0 then 1 else min(index_set(target_graph)) endif,
      int: tt = if length(target_type) = 0 then 1 else min(index_set(target_type)) endif,
   } in
      all_different(match) :: domain
      /\
      forall (i in index_set(match)) (pattern_type[i - mb + pt] = target_type[match[i] - tb + tt])
      /\
      forall (i,j in index_set(match) where i != j)
        (match[j] in target_graph[match[i]] <-> j - mb + pb in pattern_graph[i - mb + pb])
;
