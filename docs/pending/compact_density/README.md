# Files that wait for their imports

These four files are not part of the library, and nothing imports them. They import `LGTLean/Net/KernelCoupling.lean` and `LGTLean/Realization/MatterDressing.lean`, which are not in this repository yet. They were compiled against drafts of these two files only, so their theorems do not count as checked until they are built against the final versions. Then each file moves to its place, is imported in `LGTLean.lean`, and this directory is deleted.

| File | Place | Content |
|---|---|---|
| `DensityCoupling.lean.txt` | `LGTLean/Net/DensityCoupling.lean` | new values of a variable with a symmetric density; the gain from labels to the group (`LGT.densityGain_lift_le`) |
| `DensityConvergence.lean.txt` | `LGTLean/Net/DensityConvergence.lean` | the gain from the group to fine labels, up to `ε` (`LGT.exists_densityGain_le`) |
| `ClassDensity.lean.txt` | `LGTLean/Realization/ClassDensity.lean` | class densities on a compact group and the gain of a link (`LGT.CompactGroup.densityGain_link`) |
| `HeatClassDensity.lean.txt` | `LGTLean/Models/YangMills/HeatClassDensity.lean` | the heat density as an instance (`LGT.YangMills.isClassDensity_heatDensity`) |
