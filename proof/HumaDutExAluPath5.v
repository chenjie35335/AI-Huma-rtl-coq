From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero HumaDutPrfBank HumaDutPrfPort HumaDutDest.
From Huma Require Import HumaDutPrf HumaDutReadBank HumaDutEdgeRetire HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory HumaDutPrfWriter HumaDutReadRoute.
Import PrfEdge.
From Huma Require Import HumaDutArb.
Import Arb.
From Huma Require Import HumaDutArbSources HumaDutArbLatch HumaDutArbKill HumaDutArbVectors HumaDutArbBus.
Import ArbSources.
From Huma Require Import HumaDutArbIssue HumaDutArbProducer HumaDutUValue.
From Huma Require Import HumaDutArbExec HumaDutArbInteger.
From Huma Require Import HumaDutExMulMask HumaDutExMulWinner HumaDutExMulResult HumaDutStatusBits.
From Huma Require Import HumaDutExAluWinner.
Import ExMulMask StatusBits ExAluWinner.
Definition candidate5 := fmt (pin 52919 296 102 1)
  (pin 56526 365 106 32)
  (pin 236271 849 299 7)
  (pin 236270 849 298 1)
  (pin 52920 23 738 32)
  (Cat (pin 236285 849 313 5) (pin 236288 849 316 7))
  (Cat (Cat (pin 236287 849 315 1) (Lit 34 0)) (Cat (pin 236268 849 296 5) (pin 236275 849 303 6)))
  (Cat (Cat (Cat (pin 236286 849 314 32) (pin 236276 849 304 1)) (Cat (pin 236279 849 307 3) (sub 236280 849 308 7 2 5))) (Cat (Cat (pin 236282 849 310 1) (pin 236295 849 323 6)) (Cat (pin 236294 849 322 1) (pin 236284 849 312 6)))).
Lemma projection5 d st (H:observed d st) :
  fields (data st candidate5) (word st 56526) (word st 236271) (word st 236270).
Proof.
  exact (split_fields st (pin 52919 296 102 1) (pin 56526 365 106 32) (pin 236271 849 299 7) (pin 236270 849 298 1) (pin 52920 23 738 32) (Cat (pin 236285 849 313 5) (pin 236288 849 316 7)) (Cat (Cat (pin 236287 849 315 1) (Lit 34 0)) (Cat (pin 236268 849 296 5) (pin 236275 849 303 6))) (Cat (Cat (Cat (pin 236286 849 314 32) (pin 236276 849 304 1)) (Cat (pin 236279 849 307 3) (sub 236280 849 308 7 2 5))) (Cat (Cat (pin 236282 849 310 1) (pin 236295 849 323 6)) (Cat (pin 236294 849 322 1) (pin 236284 849 312 6))))
    eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl
    (proj1 (PhysicalPc.get _ _ H 56526 32 365 106 ltac:(vm_compute;auto))) (proj1 (PhysicalPc.get _ _ H 236271 7 849 299 ltac:(vm_compute;auto))) (proj1 (PhysicalPc.get _ _ H 236270 1 849 298 ltac:(vm_compute;auto)))).
Qed.
Definition lane5 : ArbIssue.lane := (Channel 5 (L 255985 862 1253) (L 256004 862 1272),
  ArbKill.Request (L 53452 380 9) (Tap 53237 193 (Some 145) 378 16) (Tap 53237 193 (Some 113) 378 16)
    (L 34921 381 434) (L 34922 383 728) (L 34923 380 7) (L 34924 381 433) (L 34925 383 727) (L 34926 384 195) (L 34927 386 178)).
Lemma lane5_position : nth_error ArbIssue.lanes 4 = Some lane5. Proof. reflexivity. Qed.
Lemma result5 d st : observed d st -> flag st 53453=false ->
  word st 53454 = field (word st 53237) 160 32.
Proof.
  intros H S. pose proof (ArbExec.path d st lane5
    (ArbExec.Route (ArbExec.packed 53237 378 16 146) (L 53454 380 143) (L 53453 301 179)
      ArbExec.bypass (ArbExec.packed 53237 378 16 160))
    H ltac:(vm_compute;repeat constructor;discriminate)) as Q.
  change (word st 53454 = if flag st 53453 then word st 57202 else field (word st 53237) 160 32) in Q.
  now rewrite S in Q.
Qed.
Lemma path5 d st : observed d st -> flag st 52919=true ->
  word st 53454=word st 56526 /\ field (word st 53237) 146 7=word st 236271 /\
  field (word st 53237) 145 1=word st 236270.
Proof.
  intros H M.
  pose proof (winner _ _ H (L 52919 296 102) (L 53233 296 953) (L 53234 301 243) (L 53235 304 362) (L 53237 378 16) candidate5
    ltac:(vm_compute;repeat constructor) ltac:(vm_compute;auto)
    ltac:(vm_compute;repeat constructor;discriminate) M) as X.
  change (word st 53237=data st candidate5) in X.
  rewrite (result5 _ _ H ltac:(rewrite (ArbInteger.exact_select _ _ H);reflexivity)),X.
  exact (projection5 _ _ H).
Qed.
