module

public import ChvatalSankoff31b.CertTable

@[expose] public section

namespace ChvatalSankoff31b

theorem shard26_c0 : checkRange mainTree 5731 27 = true := rfl
theorem shard26_c1 : checkRange mainTree 5758 28 = true := rfl
theorem shard26_c2 : checkRange mainTree 5786 27 = true := rfl
theorem shard26_c3 : checkRange mainTree 5813 28 = true := rfl
theorem shard26_c4 : checkRange mainTree 5841 27 = true := rfl
theorem shard26_c5 : checkRange mainTree 5868 28 = true := rfl
theorem shard26_c6 : checkRange mainTree 5896 27 = true := rfl
theorem shard26_c7 : checkRange mainTree 5923 28 = true := rfl

theorem shard26_ok : ∀ i, 5731 ≤ i → i < 5951 → checkIdx mainTree i = true := by
  intro i hlo hhi
  if h0 : i < 5758 then
    exact checkRange_sound shard26_c0 i (by omega) (by omega)
  else
  if h1 : i < 5786 then
    exact checkRange_sound shard26_c1 i (by omega) (by omega)
  else
  if h2 : i < 5813 then
    exact checkRange_sound shard26_c2 i (by omega) (by omega)
  else
  if h3 : i < 5841 then
    exact checkRange_sound shard26_c3 i (by omega) (by omega)
  else
  if h4 : i < 5868 then
    exact checkRange_sound shard26_c4 i (by omega) (by omega)
  else
  if h5 : i < 5896 then
    exact checkRange_sound shard26_c5 i (by omega) (by omega)
  else
  if h6 : i < 5923 then
    exact checkRange_sound shard26_c6 i (by omega) (by omega)
  else
    exact checkRange_sound shard26_c7 i (by omega) (by omega)

end ChvatalSankoff31b
