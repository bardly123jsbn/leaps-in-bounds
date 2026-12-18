# Covering designs

## Coverings from the La Jolla Covering Repository

The repository's coverings (la-jolla-covering-repository: covers.json in Zenodo record 24119701, 4.2 GB) give every upper bound in range. The file lists each covering as `"C(v,k,t)": [` followed by one block per line, so it can be read line by line rather than parsed whole; the coverings with v <= 16 and k <= 8 come in its first half, except those with t = 7. Points are numbered from 1, as in the `blocks` witness format. Every covering in range passed the checker with exactly the size in coverdata.json.

## Lean: the Schönheim bound

`formal/LeapsInBounds/Proofs/CoveringDesignSchonheim.lean` proves C(v,k,t) >= schonheim v k t for every v, k and t, with schonheim the iterated bound ceil(v/k ceil((v-1)/(k-1) ...)). The induction is on t, over a ground set `S : Finset α` in any type rather than `Fin v`, so that the blocks through a point x, with x erased, are again a covering design of `S.erase x` with no change of type. Each constant then needs only `lowerBound_of_le_schonheim (by decide)`, which evaluates the bound in the kernel; all of them build in about two seconds.

## Pitfalls

- The repository's log enters its starting values as 'JCD article' (Gordon, Kuperberg and Patashnik 1995), dated 1996. Those are the paper's tables, which credit earlier constructions in turn.
- Gordon's errata page (dmgordon.org/errata) withdraws the paper's C(14,7,3) <= 14, which came from a bug in a program, and the optimality stars on its (11,7,6) covering of 84 blocks and (14,5,3) covering of 47. Radziszowski later showed C(14,7,3) = 15.
- Sidorenko's Turán survey (1995) uses T(n,k,r) = C(n,n-r,n-k), and some of its small claims are off (T(9,7,4) = 4 where C(9,5,2) = 5; T(12,8,4) <= 26 probably means T(12,7,4)). Mills (1979) and Todorov (1985) settle every C(n,k,t) <= 3(t+2)/2 by explicit conditions on n/k; checking those conditions by script against the repository found no disagreement.
- Applegate, Rains and Sloane's C(13,7,6) >= 257 isn't in the repository, which gives 251.
- The repository's lower bounds come with no sources, and some changed between the snapshot on GitHub (2022-12) and the Zenodo release of the frozen database (2026-11), which is the one to use.

## Ideas not yet tried

- coveringrepository.com lists C(15,7,5) <= 186 against the repository's 189, with no covering available to automated access; a covering of that size would be a certificate.

- Lower bounds above the Schönheim bound in Lean: the counting argument extended with the excess of each point's degree over its minimum (as in the improved bounds for covering codes), or an exhaustive search up to symmetry whose result is checked in Lean.
- Upper bounds below the repository's records: local search on blocks (simulated annealing or tabu, as the repository's contributors used), and coverings invariant under a cyclic or affine group, which the repository's 'hill-climb on cyclic orbits' and 'affine orbits' entries used.
