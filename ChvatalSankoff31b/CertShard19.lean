module

public import ChvatalSankoff31b.CertTable

@[expose] public section

namespace ChvatalSankoff31b

theorem shard19_c0 : checkRange mainTree 4188 27 = true := rfl
theorem shard19_c1 : checkRange mainTree 4215 28 = true := rfl
theorem shard19_c2 : checkRange mainTree 4243 27 = true := rfl
theorem shard19_c3 : checkRange mainTree 4270 28 = true := rfl
theorem shard19_c4 : checkRange mainTree 4298 27 = true := rfl
theorem shard19_c5 : checkRange mainTree 4325 28 = true := rfl
theorem shard19_c6 : checkRange mainTree 4353 27 = true := rfl
theorem shard19_c7 : checkRange mainTree 4380 28 = true := rfl

theorem shard19_ok : ∀ i, 4188 ≤ i → i < 4408 → checkIdx mainTree i = true := by
  intro i hlo hhi
  if h0 : i < 4215 then
    exact checkRange_sound shard19_c0 i (by omega) (by omega)
  else
  if h1 : i < 4243 then
    exact checkRange_sound shard19_c1 i (by omega) (by omega)
  else
  if h2 : i < 4270 then
    exact checkRange_sound shard19_c2 i (by omega) (by omega)
  else
  if h3 : i < 4298 then
    exact checkRange_sound shard19_c3 i (by omega) (by omega)
  else
  if h4 : i < 4325 then
    exact checkRange_sound shard19_c4 i (by omega) (by omega)
  else
  if h5 : i < 4353 then
    exact checkRange_sound shard19_c5 i (by omega) (by omega)
  else
  if h6 : i < 4380 then
    exact checkRange_sound shard19_c6 i (by omega) (by omega)
  else
    exact checkRange_sound shard19_c7 i (by omega) (by omega)

end ChvatalSankoff31b
