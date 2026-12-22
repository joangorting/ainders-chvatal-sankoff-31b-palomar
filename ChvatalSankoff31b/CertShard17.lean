module

public import ChvatalSankoff31b.CertTable

@[expose] public section

namespace ChvatalSankoff31b

theorem shard17_c0 : checkRange mainTree 3747 27 = true := rfl
theorem shard17_c1 : checkRange mainTree 3774 28 = true := rfl
theorem shard17_c2 : checkRange mainTree 3802 27 = true := rfl
theorem shard17_c3 : checkRange mainTree 3829 28 = true := rfl
theorem shard17_c4 : checkRange mainTree 3857 27 = true := rfl
theorem shard17_c5 : checkRange mainTree 3884 28 = true := rfl
theorem shard17_c6 : checkRange mainTree 3912 27 = true := rfl
theorem shard17_c7 : checkRange mainTree 3939 28 = true := rfl

theorem shard17_ok : ∀ i, 3747 ≤ i → i < 3967 → checkIdx mainTree i = true := by
  intro i hlo hhi
  if h0 : i < 3774 then
    exact checkRange_sound shard17_c0 i (by omega) (by omega)
  else
  if h1 : i < 3802 then
    exact checkRange_sound shard17_c1 i (by omega) (by omega)
  else
  if h2 : i < 3829 then
    exact checkRange_sound shard17_c2 i (by omega) (by omega)
  else
  if h3 : i < 3857 then
    exact checkRange_sound shard17_c3 i (by omega) (by omega)
  else
  if h4 : i < 3884 then
    exact checkRange_sound shard17_c4 i (by omega) (by omega)
  else
  if h5 : i < 3912 then
    exact checkRange_sound shard17_c5 i (by omega) (by omega)
  else
  if h6 : i < 3939 then
    exact checkRange_sound shard17_c6 i (by omega) (by omega)
  else
    exact checkRange_sound shard17_c7 i (by omega) (by omega)

end ChvatalSankoff31b
