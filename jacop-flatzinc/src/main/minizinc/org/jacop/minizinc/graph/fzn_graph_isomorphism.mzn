% the target nodes are index_set(target), the pattern nodes index_set(pattern) = index_set(map)
predicate jacop_graph_isomorphism(array[int] of set of int: target, array[int] of set of int: pattern,
				  array[int] of int: target_type, array[int] of int: pattern_type,
				  array[int] of var int: map, int: target_min_index, int: pattern_min_index);


predicate fzn_graph_isomorphism(array[int] of set of int: target, array[int] of set of int: pattern,
			    array[int] of int: target_type, array[int] of int: pattern_type,
			    array[int] of var int: map) =
    jacop_graph_isomorphism(target, pattern, target_type, pattern_type, map,
                            if length(target) = 0 then 1 else min(index_set(target)) endif,
                            if length(pattern) = 0 then 1 else min(index_set(pattern)) endif);
