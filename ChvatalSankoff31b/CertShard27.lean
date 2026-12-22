module

public import ChvatalSankoff31b.CertTable

@[expose] public section

namespace ChvatalSankoff31b

theorem shard27_c0 : checkRange mainTree 5951 27 = true := rfl
theorem shard27_c1 : checkRange mainTree 5978 28 = true := rfl
theorem shard27_c2 : checkRange mainTree 6006 27 = true := rfl
theorem shard27_c3 : checkRange mainTree 6033 28 = true := rfl
theorem shard27_c4 : checkRange mainTree 6061 28 = true := rfl
theorem shard27_c5 : checkRange mainTree 6089 27 = true := rfl
theorem shard27_c6 : checkRange mainTree 6116 28 = true := rfl
theorem shard27_c7 : checkRange mainTree 6144 28 = true := rfl

theorem shard27_ok : ∀ i, 5951 ≤ i → i < 6172 → checkIdx mainTree i = true := by
  intro i hlo hhi
  if h0 : i < 5978 then
    exact checkRange_sound shard27_c0 i (by omega) (by omega)
  else
  if h1 : i < 6006 then
    exact checkRange_sound shard27_c1 i (by omega) (by omega)
  else
  if h2 : i < 6033 then
    exact checkRange_sound shard27_c2 i (by omega) (by omega)
  else
  if h3 : i < 6061 then
    exact checkRange_sound shard27_c3 i (by omega) (by omega)
  else
  if h4 : i < 6089 then
    exact checkRange_sound shard27_c4 i (by omega) (by omega)
  else
  if h5 : i < 6116 then
    exact checkRange_sound shard27_c5 i (by omega) (by omega)
  else
  if h6 : i < 6144 then
    exact checkRange_sound shard27_c6 i (by omega) (by omega)
  else
    exact checkRange_sound shard27_c7 i (by omega) (by omega)

end ChvatalSankoff31b
