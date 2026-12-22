module

public import ChvatalSankoff31b.CertTable

@[expose] public section

namespace ChvatalSankoff31b

theorem shard18_c0 : checkRange mainTree 3967 27 = true := rfl
theorem shard18_c1 : checkRange mainTree 3994 28 = true := rfl
theorem shard18_c2 : checkRange mainTree 4022 27 = true := rfl
theorem shard18_c3 : checkRange mainTree 4049 28 = true := rfl
theorem shard18_c4 : checkRange mainTree 4077 28 = true := rfl
theorem shard18_c5 : checkRange mainTree 4105 27 = true := rfl
theorem shard18_c6 : checkRange mainTree 4132 28 = true := rfl
theorem shard18_c7 : checkRange mainTree 4160 28 = true := rfl

theorem shard18_ok : ∀ i, 3967 ≤ i → i < 4188 → checkIdx mainTree i = true := by
  intro i hlo hhi
  if h0 : i < 3994 then
    exact checkRange_sound shard18_c0 i (by omega) (by omega)
  else
  if h1 : i < 4022 then
    exact checkRange_sound shard18_c1 i (by omega) (by omega)
  else
  if h2 : i < 4049 then
    exact checkRange_sound shard18_c2 i (by omega) (by omega)
  else
  if h3 : i < 4077 then
    exact checkRange_sound shard18_c3 i (by omega) (by omega)
  else
  if h4 : i < 4105 then
    exact checkRange_sound shard18_c4 i (by omega) (by omega)
  else
  if h5 : i < 4132 then
    exact checkRange_sound shard18_c5 i (by omega) (by omega)
  else
  if h6 : i < 4160 then
    exact checkRange_sound shard18_c6 i (by omega) (by omega)
  else
    exact checkRange_sound shard18_c7 i (by omega) (by omega)

end ChvatalSankoff31b
