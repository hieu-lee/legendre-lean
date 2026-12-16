# Independent Lean source survey

These repositories were inspected for useful definitions and proof leads.
This project did not copy code or assume the conclusions below.

- [Hieu's earlier Legendre project, 50ead60](https://github.com/hieu-lee/legendre-conjecture/tree/50ead6007d1b52e4f319011db3721e07845e29e6)
  distinguishes its Lean-checked finite prefix and 95-factor construction from
  paper-only steps. Its square-class and interval-sieve modules informed the
  comparison of approaches. No root license was found, and no code was copied.
- [Lean Nagura development, 494716a](https://github.com/lim-tan90/legendre-conjecture-lean/tree/494716a7b44b9e7570a946d3f676c5bff6852a55)
  is Apache-2.0 and includes a proof of a prime in `(x, 6x/5]` for integral
  `x ≥ 25`. This is a linear-scale interval, not a Legendre proof.
- [Four-hypothesis P₂ development, 9de9031](https://github.com/Geofront33/legendre-p2/tree/9de9031085733f7060e4102fda4c7d198b4df8f8)
  and [another P₂ development, 712e902](https://github.com/bernkastel299792458/legendre-almost-primes/tree/712e9027e019827c8dfe6b7d5d3948885681399d)
  were checked for their stated analytic inputs. They are not imported.
- [Two-error rank formalization, 87c1bed](https://github.com/Hatakuwatsuki/lean-two-error-rank/tree/87c1bed5f1bc97c7a3e446f2c1b40e106a17e2b6)
  formalizes a dyadic error-rank estimate, a useful finite comparison idea.
  No root license was found, and no code was copied.

The local squarefree 33-factor theorem and all new square-window methods in
this project were written independently and checked in this repository.
