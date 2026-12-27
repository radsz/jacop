%-----------------------------------------------------------------------------%
% Reified sum_set: b holds iff total is the sum of weights[j] over the j with
% values[j] in selected. The standard predicate tests j in selected, the index
% instead of the value, so b <-> sum_set([2,1,0], [0,2,1], s, t) summed the
% weights of 1, 2 and 3 in s; SumWeightedSet cannot be reified, so the reified
% constraint keeps the decomposition of the standard fzn_sum_set.
%-----------------------------------------------------------------------------%
predicate fzn_sum_set_reif(array[int] of int: values, array[int] of int: weights,
                           var set of int: selected, var int: total, var bool: b) =
    b <-> total == sum(j in index_set(values)) ((values[j] in selected) * weights[j]);
