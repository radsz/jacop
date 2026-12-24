% the pattern nodes are numbered from min_index, the target nodes from target_min_index
predicate jacop_sub_digraph_match(array[int] of int: target, array[int] of int: pattern,
				  array[int] of int: target_node_type, array[int] of int: pattern_node_type, array[int] of var int: match, int: min_index, int: target_min_index);

predicate fzn_sub_digraph_match(array[int,int] of int: target, array[int,int] of int: pattern,
                                array[int] of int: target_node_type, array[int] of int: pattern_node_type, array[int] of var int: match, int: lm) =
     let { int: lt = if length(target_node_type) = 0 then 1 else min(index_set(target_node_type)) endif } in
     jacop_sub_digraph_match(array1d(target), array1d(pattern), target_node_type, pattern_node_type, match, lm, lt)
;

