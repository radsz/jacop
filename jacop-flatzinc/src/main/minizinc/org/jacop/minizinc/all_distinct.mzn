% JaCoP posts this predicate as a global constraint that has no reified form: used in a
% reified or negated context, MiniZinc stops with "... is used in a reified context but no
% reified version is available".
%-----------------------------------------------------------------------------%
% Constrains the array of objects 'x' to be all different.
%-----------------------------------------------------------------------------%
predicate all_distinct(array[int] of var int: x) =
	  jacop_alldistinct(x);

%    = forall(i,j in index_set(x) where i < j) ( x[i] != x[j] );


predicate jacop_alldistinct(array[int] of var int: x);

% predicate jacop_alldistinct_reif(array[int] of var int: x, var bool: n) =
%     abort("Reified all_distinct/1 is not supported.");
