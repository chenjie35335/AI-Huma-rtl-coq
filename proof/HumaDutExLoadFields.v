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
From Huma Require Import HumaDutStqWrite HumaDutLdTrace HumaDutExLoadRob
  HumaDutExLoadRetire HumaDutExLoadFlops.
Module ExLoadFields.
Import ExLoadRob ExLoadRetire ExLoadFlops.
Definition field (snapshots:nat->IFF) j q o w :=
  match j with
  | O => StqWrite.cut (item (fst (snapshots O)) q) o w
  | S k => StqWrite.cut (word (fst (snapshots k)) (id image)) (start q+o) w
  end.
Definition read snapshots j i := field snapshots j (robno (fst (snapshots j)) i).
Lemma projected startState env snapshots j q o w :
  DutTrace.legal startState env snapshots j -> 0 <= q < 128 ->
  ((o=38 /\ w=32) \/ (o=0 /\ w=6) \/ (o=6 /\ w=32)) ->
  StqWrite.cut (item (fst (snapshots j)) q) o w = field snapshots j q o w.
Proof.
  intros L Q T. destruct j as [|j];[reflexivity|].
  destruct (ExLoadFlops.certified _ Q) as [P [W D]].
  pose proof (fields _ Q) as F. unfold layout in F. rewrite !andb_true_iff in F.
  destruct F as [[[[[A B] C] _] _] _].
  destruct T as [[-> ->]|[[-> ->]|[-> ->]]].
  - exact (ExLoadFlops.projected _ _ _ _ _ _ 38 32 L Q ltac:(lia) ltac:(lia) ltac:(lia) C P).
  - exact (ExLoadFlops.projected _ _ _ _ _ _ 0 6 L Q ltac:(lia) ltac:(lia) ltac:(lia) A W).
  - exact (ExLoadFlops.projected _ _ _ _ _ _ 6 32 L Q ltac:(lia) ltac:(lia) ltac:(lia) B D).
Qed.
Theorem on_trace startState env snapshots j i :
  DutTrace.legal startState env snapshots j -> (i < 8)%nat ->
  let x := LdTrace.report (fst (snapshots j)) i in
  bitSlice x 38 70 = read snapshots j i 38 32 /\
  bitSlice x 0 6 = read snapshots j i 0 6 /\
  bitSlice x 6 38 = read snapshots j i 6 32.
Proof.
  intros L I x. destruct (ExLoadRetire.on_trace _ _ _ _ _ L I) as [Q E].
  unfold x. rewrite E. split.
  - exact (projected _ _ _ _ _ 38 32 L Q ltac:(auto)).
  - split;[exact (projected _ _ _ _ _ 0 6 L Q ltac:(auto))|exact (projected _ _ _ _ _ 6 32 L Q ltac:(auto))].
Qed.
End ExLoadFields.
