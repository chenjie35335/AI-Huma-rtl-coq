From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutEdge HumaDutCapture
  HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2 HumaDutSlotsBank3
  HumaDutSlotsBank4 HumaDutCapture2 HumaStore.
Import Capture.
From Huma Require Import HumaDutStq HumaDutStqLanes HumaDutStqPack HumaDutStqArray.
Import Stq StqPack StqArray.
From Huma Require Import HumaDutStqRead HumaDutStqPorts0 HumaDutStqPorts1.
From Huma Require Import HumaDutStqTrace HumaDutStqUpdate HumaDutStqWrite LatestVisibleWrite.
From Huma Require Import HumaDutStqHistory HumaDutStoreBus HumaDutStoreDecode
 HumaDutStoreDecodeData HumaDutLoadAddress.
From Huma Require Import HumaDutStqCommit HumaDutStqGates0 HumaDutStqGates1
  HumaDutStqEffects HumaDutLoadHistory HumaDutLoadFetch HumaDutLoadDecode
  HumaDutNpc HumaDutNpcRob HumaDutEdgeRetire.
Import StqTrace StqCommit StqHistory StqWrite.
From Huma Require Import HumaDutStqProtocol HumaDutReadRoute.
Import StqProtocol LoadLogic.
From Huma Require Import HumaDutSqWbd HumaDutSqCursor.
Import SqWbd SqCursor.
From Huma Require Import HumaDutSqGates.
Import SqGates.
From Huma Require Import HumaDutSqPrefix HumaDutCsrIrq HumaDutLdEnable HumaDutRobFlags.
From Huma Require Import HumaDutSqFlush HumaDutUpstream.
From Huma Require Import HumaDutSqNormal HumaDutNoWrite HumaDutLdStep HumaDutRdStep HumaDutChecker
  HumaDutRead HumaDutReadLanes HumaDutReadZero HumaDutRetire HumaDutFetchLine HumaDutLdTrace HumaDutCapture0.
From Huma Require Import HumaDutLdRefine HumaDutLdClass HumaDutLdFault HumaDutReadTree.
From Huma Require Import HumaDutMemAlign HumaDutWalkNextGate.
Module FaultData.
Definition aligned st :=
 let w:=LoadDecode.raw_size st in let a:=LoadAddress.va st in
 (w=32 -> a mod 4=0) /\ (w=16 -> a mod 2=0).
Definition permitted st :=
 if WalkGate.enabled_d st then
   (if flag st 212934 then flag st 83578 || flag st 83546 else flag st 83546)
 else true.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation B:=(PhysicalGuard.read d st).
Lemma byte : PhysicalGuard.active st -> LoadDecode.accepted st = true ->
  let w := LoadDecode.raw_size st in
  B 212674 (8 =? w).
Proof.
  intros A E w. destruct (LoadDecode.decode_paths _ _ H A) as (_ & _ & _ & _ & _ & [Z0 V]).
  rewrite E in Z0,V. fold w in Z0,V.
  assert (Test:forall k n c,
    row_at cells 270 n = Some (eqn k (test (RV.lit 7 c) (node 209380))) ->
    0 <= c < 2^7 -> B k (c =? w)).
  { intros k n c T C. apply (compute _ _ H _ _ _ _ _ _ T).
    unfold test,ev,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold ev in V. rewrite V.
    change (ev d st (RV.resize 1 (RV.lit 1 (Z.b2z ((c mod 2^7) =? (w mod 2^7))))) =
       value 1 (Z.b2z (c =? w))).
    rewrite (Z.mod_small _ _ C),(Z.mod_small _ _ Z0). destruct (_ =? _);reflexivity. }
  exact (Test 212674 470%nat 8 ltac:(vm_compute;reflexivity) ltac:(lia)).
Qed.
Lemma permission : flag st 213711=false <-> permitted st=true.
Proof.
  pose proof (ReadRoute.bit_value _ _ _ _ (gate_neg _ _ H 213711 828 675 213597 _
    ltac:(vm_compute;reflexivity) (tap_bit _ _ H 213597 828 566 ltac:(vm_compute;auto)))) as Q.

  assert (O:good d st 1 (RV.lit 1 1) (Z.b2z true)) by (split;[cbn;lia|reflexivity]).
  pose proof (ReadRoute.bit_value _ _ _ _ (ReadTree.select_bit d st H 213597 828 566 99402
    (node 213569) (RV.lit 1 1) _ _ true ltac:(vm_compute;reflexivity)
    (tap_bit _ _ H 99402 828 456 ltac:(vm_compute;auto))
    (ReadTree.good_bit _ _ _ _ (tap_bit _ _ H 213569 277 135 ltac:(vm_compute;auto))) O)) as R.
  pose proof (ReadRoute.bit_value _ _ _ _ (ReadRoute.logic_mux _ _ H 213569 277 135 212934 213559 83546 _ _ _
    ltac:(vm_compute;reflexivity) (tap_bit _ _ H 212934 131 54 ltac:(vm_compute;auto))
    (tap_bit _ _ H 213559 270 466 ltac:(vm_compute;auto))
    (tap_bit _ _ H 83546 269 637 ltac:(vm_compute;auto)))) as S.
  pose proof (ReadRoute.bit_value _ _ _ _ (gate_or _ _ H 213559 270 466 83578 83546 _ _
    ltac:(vm_compute;reflexivity) (tap_bit _ _ H 83578 269 636 ltac:(vm_compute;auto))
    (tap_bit _ _ H 83546 269 637 ltac:(vm_compute;auto)))) as T.
  rewrite Q,R,S,T. unfold permitted. rewrite (ReadRoute.bit_value _ _ _ _ (proj2 (WalkGate.satp_bits d st H))). apply negb_false_iff.

Qed.
Lemma alignment : PhysicalGuard.active st -> LoadDecode.accepted st=true ->
 LdClass.memory st -> (flag st 213849=false <-> aligned st).
Proof.
 intros A E M.
  destruct (MemAlign.gates _ _ H A E) as [G [J K]]. destruct (MemAlign.slices _ _ H) as [W T].
  pose proof (ReadRoute.logic_mux _ _ H 212680 828 42 212664 212654 212674 _ _ _
    ltac:(vm_compute;reflexivity) K T (byte A E)) as X.
  pose proof (ReadRoute.logic_mux _ _ H 212700 828 146 212692 212640 212680 _ _ _
    ltac:(vm_compute;reflexivity) J W X) as Y.
  pose proof (ReadRoute.bit_value _ _ _ _ (ReadRoute.logic_mux _ _ H 212721 828 249 212713 212625 212700 _ _ _
    ltac:(vm_compute;reflexivity) G (tap_bit _ _ H 212625 827 980 ltac:(vm_compute;auto)) Y)) as V.
 destruct (LdFault.data d st H M A E) as (_ & _ & _ & _ & D).
 rewrite D,V,negb_false_iff. unfold aligned.
 assert (W0:LoadDecode.raw_size st=8 \/ LoadDecode.raw_size st=16 \/ LoadDecode.raw_size st=32).
 { unfold LdClass.memory,LoadDecode.load,LoadDecode.store,hit in M.
   unfold LoadDecode.raw_size,LoadDecode.size,hit.
   revert M. generalize (decode st mod 2^32). intros z M0.
   rewrite !orb_true_iff in M0. repeat rewrite Z.eqb_eq in M0.
   repeat destruct M0 as [M0|M0];subst;cbn;auto. }
 destruct W0 as [-> | [-> | ->]];cbn [Z.eqb Pos.eqb];try rewrite Z.eqb_eq;intuition lia.
Qed.
Theorem vector : PhysicalGuard.active st -> LoadDecode.accepted st=true ->
 LdClass.memory st -> (word st 99521=0 <-> aligned st /\ permitted st=true).
Proof.
 intros A E M. rewrite <- (alignment A E M),<- permission,<- orb_false_iff.
 change (word st 99521=0 <-> LoadDecode.fault st=false).
 rewrite <- (LdRefine.vector _ _ H A E M). split.
 - intro X. unfold flag. rewrite X. reflexivity.
 - exact (LdStep.zero _ _ H 99521 831 429 ltac:(vm_compute;auto)).
Qed.
End Circuit.
End FaultData.
