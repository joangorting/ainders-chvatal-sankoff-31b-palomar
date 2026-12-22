module

public import ChvatalSankoff31b.CertTable

@[expose] public section

namespace ChvatalSankoff31b

theorem shard08_c0 : checkRange mainTree 1763 27 = true := rfl
theorem shard08_c1 : checkRange mainTree 1790 28 = true := rfl
theorem shard08_c2 : checkRange mainTree 1818 27 = true := rfl
theorem shard08_c3 : checkRange mainTree 1845 28 = true := rfl
theorem shard08_c4 : checkRange mainTree 1873 27 = true := rfl
theorem shard08_c5 : checkRange mainTree 1900 28 = true := rfl
theorem shard08_c6 : checkRange mainTree 1928 27 = true := rfl
theorem shard08_c7 : checkRange mainTree 1955 28 = true := rfl

theorem shard08_ok : ∀ i, 1763 ≤ i → i < 1983 → checkIdx mainTree i = true := by
  intro i hlo hhi
  if h0 : i < 1790 then
    exact checkRange_sound shard08_c0 i (by omega) (by omega)
  else
  if h1 : i < 1818 then
    exact checkRange_sound shard08_c1 i (by omega) (by omega)
  else
  if h2 : i < 1845 then
    exact checkRange_sound shard08_c2 i (by omega) (by omega)
  else
  if h3 : i < 1873 then
    exact checkRange_sound shard08_c3 i (by omega) (by omega)
  else
  if h4 : i < 1900 then
    exact checkRange_sound shard08_c4 i (by omega) (by omega)
  else
  if h5 : i < 1928 then
    exact checkRange_sound shard08_c5 i (by omega) (by omega)
  else
  if h6 : i < 1955 then
    exact checkRange_sound shard08_c6 i (by omega) (by omega)
  else
    exact checkRange_sound shard08_c7 i (by omega) (by omega)

end ChvatalSankoff31b
