module

public import ChvatalSankoff31b.CertTable

@[expose] public section

namespace ChvatalSankoff31b

theorem shard09_c0 : checkRange mainTree 1983 27 = true := rfl
theorem shard09_c1 : checkRange mainTree 2010 28 = true := rfl
theorem shard09_c2 : checkRange mainTree 2038 27 = true := rfl
theorem shard09_c3 : checkRange mainTree 2065 28 = true := rfl
theorem shard09_c4 : checkRange mainTree 2093 28 = true := rfl
theorem shard09_c5 : checkRange mainTree 2121 27 = true := rfl
theorem shard09_c6 : checkRange mainTree 2148 28 = true := rfl
theorem shard09_c7 : checkRange mainTree 2176 28 = true := rfl

theorem shard09_ok : ∀ i, 1983 ≤ i → i < 2204 → checkIdx mainTree i = true := by
  intro i hlo hhi
  if h0 : i < 2010 then
    exact checkRange_sound shard09_c0 i (by omega) (by omega)
  else
  if h1 : i < 2038 then
    exact checkRange_sound shard09_c1 i (by omega) (by omega)
  else
  if h2 : i < 2065 then
    exact checkRange_sound shard09_c2 i (by omega) (by omega)
  else
  if h3 : i < 2093 then
    exact checkRange_sound shard09_c3 i (by omega) (by omega)
  else
  if h4 : i < 2121 then
    exact checkRange_sound shard09_c4 i (by omega) (by omega)
  else
  if h5 : i < 2148 then
    exact checkRange_sound shard09_c5 i (by omega) (by omega)
  else
  if h6 : i < 2176 then
    exact checkRange_sound shard09_c6 i (by omega) (by omega)
  else
    exact checkRange_sound shard09_c7 i (by omega) (by omega)

end ChvatalSankoff31b
