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
From Huma Require Import HumaDutExMulStep.
From Huma Require HumaMul.
Module ExMulIdle.
Record port := Port {
  valid:link; allow0:link; allow1:link; survivor0:link; survivor1:link;
  remain:link; keep:link; full:link; space:link; en:link; accept:link }.
Definition p0 := Port (L 236944 849 972) (L 56644 306 219) (L 56656 306 220)
  (L 56645 309 8) (L 56657 309 9) (L 56677 356 153) (L 56678 357 299)
  (L 56681 315 297) (L 56682 322 694) (L 52738 296 92) (L 56683 325 113).
Definition p2 := Port (L 236957 849 985) (L 56728 306 221) (L 56740 306 222)
  (L 56729 309 10) (L 56741 309 11) (L 56759 356 156) (L 56760 357 300)
  (L 56763 315 300) (L 56764 322 696) (L 52825 296 97) (L 56765 325 115).
Definition survivors p := join 2 1 (op (survivor1 p)) (op (survivor0 p)).
Definition occupied p i := tap_expr 1 (ReadZero.t (valid p) 2 i).
Definition table p :=
  atwidth (valid p) 2 /\ atwidth (allow0 p) 1 /\ atwidth (allow1 p) 1 /\
  atwidth (remain p) 2 /\ atwidth (keep p) 2 /\ atwidth (en p) 1 /\
  drives (survivor0 p) 1 (la (occupied p 0) (op (allow0 p))) /\
  drives (survivor1 p) 1 (la (occupied p 1) (op (allow1 p))) /\
  drives (keep p) 2 (VExprBinOp VBinBAnd (survivors p) (op (remain p))) /\
  drives (full p) 1 (VExprUniOp VUniAnd (survivors p)) /\
  drives (space p) 1 (VExprUniOp VUniNot (op (full p))) /\
  drives (accept p) 1 (la (op (en p)) (op (space p))).
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Lemma accepted p : table p -> word st (id (valid p)) = 0 -> flag st (id (en p)) = true ->
  flag st (id (accept p)) = true /\ word st (id (keep p)) = 0.
Proof.
  intros (V & A & B & R & K & E & X & Y & T & F & S & P) N M.
  pose proof (proj2 (PhysicalPc.get _ _ H _ _ _ _ V)) as Z. rewrite N in Z.
  pose proof (tap_bit _ _ H _ _ _ E) as O. rewrite M in O.
  assert (D:ev d st (occupied p 0) = value 1 0 /\ ev d st (occupied p 1) = value 1 0).
  { unfold occupied,tap_expr,ReadZero.t. cbn [offset key]. unfold ev,node. cbn [evalExpr]. unfold rd in Z.
    rewrite Z. split;reflexivity. }
  pose proof (logical _ _ H _ _ _ false (flag st (id (allow0 p))) X (proj1 D) (tap_bit _ _ H _ _ _ A)) as L.
  pose proof (logical _ _ H _ _ _ false (flag st (id (allow1 p))) Y (proj2 D) (tap_bit _ _ H _ _ _ B)) as U.
  pose proof (join_value d st 1 1 (op (survivor1 p)) (op (survivor0 p)) 0 0
    ltac:(lia) ltac:(lia) U L) as G.
  change (ev d st (survivors p) = value 2 0) in G.
  assert (D1:PhysicalGuard.read d st (id (full p)) false).
  { apply (Frame.compute _ _ H _ _ _ _ _ _ F). unfold ev,RV.resize,RV.cast.
    cbn [evalExpr]. fold (ev d st). rewrite G. reflexivity. }
  assert (D2:PhysicalGuard.read d st (id (space p)) true).
  { apply (Frame.compute _ _ H _ _ _ _ _ _ S). unfold ev,op,node,RV.resize,RV.cast.
    cbn [evalExpr]. unfold PhysicalGuard.read in D1. rewrite D1. reflexivity. }
  split;[exact (ReadRoute.bit_value _ _ _ true (logical _ _ H _ _ _ true true P O D2))|].
  destruct (PhysicalPc.get _ _ H _ _ _ _ R) as [Q I].
  assert (D3:rd d st (id (keep p)) = value 2 0).
  { apply (Frame.compute _ _ H _ _ _ _ _ _ T). apply Pack.resize_same;[lia|lia|].
    change (ev d st (op (remain p)) = value 2 (word st (id (remain p)))) in I.
    unfold ev. cbn [evalExpr]. fold (ev d st). rewrite G,I.
    change (value 2 (Z.land 0 ((word st (id (remain p)) mod 2^2) mod 2^2)) = value 2 0).
    rewrite Z.land_0_l. reflexivity. }
  rewrite (proj1 (typed _ _ H _ _ _ _ K)) in D3. unfold word. rewrite D3. reflexivity.
Qed.
End Run.
Lemma valid0 : table p0. Proof. vm_compute;repeat constructor. Qed.
Lemma valid2 : table p2. Proof. vm_compute;repeat constructor. Qed.
Theorem trace0 start env snapshots j c :
  DutTrace.legal start env snapshots (S j) -> DutTrace.signal (env j) reset_n_id 1 1 ->
  let st := fst (snapshots j) in let after := fst (snapshots (S j)) in
  word st 236250 = HumaMul.code c -> flag st 236254 = false ->
  word st 236944 = 0 -> flag st 52738 = true -> flag after 53563 = false ->
  flag after 56672 = true /\
  word after 53437 = HumaMul.expected c (word st 236262) (word st 236264) /\
  bitSlice (word after 53201) 146 153 = word st 236242.
Proof.
  intros L R st after F W V E N.
  destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
  destruct (accepted d st H p0 valid0 V E) as [A K].
  exact (ExMulStep.trace0 _ _ _ _ c L R F W A K N).
Qed.
Theorem trace2 start env snapshots j c :
  DutTrace.legal start env snapshots (S j) -> DutTrace.signal (env j) reset_n_id 1 1 ->
  let st := fst (snapshots j) in let after := fst (snapshots (S j)) in
  word st 236772 = HumaMul.code c -> flag st 236776 = false ->
  word st 236957 = 0 -> flag st 52825 = true -> flag after 53563 = false ->
  flag after 56756 = true /\
  word after 53444 = HumaMul.expected c (word st 236784) (word st 236786) /\
  bitSlice (word after 53218) 146 153 = word st 236764.
Proof.
  intros L R st after F W V E N.
  destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
  destruct (accepted d st H p2 valid2 V E) as [A K].
  exact (ExMulStep.trace2 _ _ _ _ c L R F W A K N).
Qed.
End ExMulIdle.
