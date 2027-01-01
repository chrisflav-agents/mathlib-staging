# braid_cat0 scripts

Python (brute-force) companions to `MathlibStaging/GroupTheory/Braid/` and `blueprint/braid-cat0.md`.
Run from this directory. `jeong.py` is the shared library; the others import it.

- `jeong.py`: reference implementation of `NCP_n`, duality and Jeong's Conditions I–IV
  (arXiv:2009.09350, §2.7). Library only.
- `run_both.py N`: enumerate chains of `NCP_N`, list those where both `F` and `F*` satisfy I–IV
  (`python3 run_both.py 8`); writes `badN.pkl`.
- `analyze8.py`: analyse the n = 8 failures (run after `run_both.py 8`); writes `failing8_all.txt`.
  `failing8_orbits.txt` holds the committed orbit representatives.
- `shortcut.py N`: test the refined (HKS shortcut) Condition IV on the chains.
- `witness8.py`: build the witnesses for `{1234|5678}` and `{12|34|56|78}` in `NCP_8`.
- `emit8.py`: print `MathlibStaging/GroupTheory/Braid/Jeong8.lean` from those witnesses
  (`python3 emit8.py > ../../MathlibStaging/GroupTheory/Braid/Jeong8.lean`).
- `gen_data.py N`: generate the Lean certificate data module `Braid.Jeong.Check.DataN`.
- `artin_check.py`: checks with the faithful Artin action of `B_n` on the free group.
