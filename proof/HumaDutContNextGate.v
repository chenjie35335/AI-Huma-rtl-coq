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
From Huma Require Import HumaDutBus HumaDutSlots HumaDutRetire HumaDutSlotsBank1
  HumaDutCapture HumaDutCapture1 HumaDutInput HumaDutWb HumaDutEdge.
Import Bus Capture.
From Huma Require Import HumaDutDest HumaDutSlotsBank3 HumaDutSlotsBank4
  HumaDutCapture3 HumaDutEdgeRetire HumaDutCsrIrq HumaDutLoadCore.
From Huma Require Import HumaDutPc HumaDutLdEnable HumaDutLdTrace
  HumaDutSlotsBank2 HumaDutCapture2 HumaDutStqTrace HumaDutStqProtocol
  HumaDutStqCommit HumaStore HumaDutReadRoute.
Import LoadLogic.
From Huma Require Import HumaDutWalkPorts HumaDutNpcRob.
From Huma Require Import HumaDutNpc HumaDutNpcCert HumaDutNpcTrace
 HumaDutMemoryValid HumaDutReclaim HumaDutSlotsBank0 HumaDutCapture0 HumaDutContNextPrefix.
Import MemoryValid.
Module ContGate.
Definition enabled st i := pick st 1 (lane i) =? 1.
Definition active st i := EdgeRetire.rob_valid st i =? 1.
Definition rst st := flag st 2.
Definition seen st := flag st 235474.
Definition expected st := word st 232939.
Definition cur st i := prior st i pc pc_in.
Definition successor st i := prior st i nextpc nextpc_in.
Definition diagnostic st n := DutTrace.guarded st (nth n assert_ports (0,0)).

Lemma context start env snapshots j :
  DutTrace.legal start env snapshots j ->
  let st := fst (snapshots j) in
  exists d, observed d st /\ PhysicalGuard.read d st 2 (rst st) /\
    DutTrace.signal (env j) reset_n_id 1 (Z.b2z (rst st)).
Proof.
  intros L st. destruct (DutInput.at_edge _ _ _ _ L) as [d [H [I D]]].
  destruct (D _ _ _ Retire.reset_row) as [z [B Z]].
  change (0 <= z < 2) in B. change (sfind 2 (env j) = value 1 z) in Z.
  assert (Y : exists b, z=Z.b2z b).
  { assert (z=0 \/ z=1) as [-> | ->] by lia; [exists false|exists true];reflexivity. }
  destruct Y as [b ->]. exists d. split;[exact H|].
  assert (R : PhysicalGuard.read d st 2 b) by exact (eq_trans (I _ _ _ Retire.reset_row) Z).
  unfold rst. rewrite (ReadRoute.bit_value _ _ _ _ R). exact (conj R (conj B Z)).
Qed.

Section Circuit.
Variables d st:State.
Hypothesis H : observed d st.
Hypothesis R : PhysicalGuard.read d st 2 (rst st).
Local Notation B := (PhysicalGuard.read d st).
Local Notation E := (ev d st).

Lemma mask : word st 173650 = if rst st then word st 58583 else 0.
Proof.
  destruct (PhysicalPc.get _ _ H 58583 8 296 549 ltac:(vm_compute;auto)) as [D F].
  pose proof (EdgeRetire.masked_value _ _ _ _ H R D F) as W.
  rewrite (proj1 (typed _ _ H 298 1056 173650 8 ltac:(vm_compute;auto))) in W.
  unfold word at 1. rewrite W. reflexivity.
Qed.
Lemma live i : enabled st i = (rst st && active st i).
Proof.
  unfold enabled,active,lane,pick,EdgeRetire.rob_valid. cbn [offset key].
  rewrite mask. destruct (rst st);[reflexivity|].
  rewrite Reclaim.extract, Z.bits_0 by lia. reflexivity.
Qed.
Lemma slot i : (i<8)%nat ->
  E (tap_expr 1 (lane i)) = value 1 (Z.b2z (enabled st i)).
Proof.
  intro I. assert (T : proper 1 (lane i)).
  { split;[change (located 298 1056 173650 8);vm_compute;auto|cbn;lia]. }
  destruct (good_tap _ _ H 1 _ ltac:(lia) T) as [W A].
  unfold enabled. rewrite A. change (0 <= pick st 1 (lane i) < 2) in W.
  destruct (pick st 1 (lane i) =? 1) eqn:D.
  - apply Z.eqb_eq in D. now rewrite D.
  - apply Z.eqb_neq in D. replace (pick st 1 (lane i)) with 0 by lia. reflexivity.
Qed.
Lemma port_bit k p v b :
  row_at outputs 0 p = Some (eqn v (node k)) ->
  B k b -> (DutTrace.signal st v 1 1 <-> b = true).
Proof.
  intros T K. split.
  - intros [_ X]. destruct b;[reflexivity|].
    assert (P : NS.rhs d st (eqn v (node k)) = one 0).
    { unfold NS.rhs,eqn,RV.resize,RV.cast,node. cbn [RV.rhs evalExpr].
      unfold PhysicalGuard.read in K. now rewrite K. }
    pose proof (NS.driver_value _ _ _ _ _ _ _ (expose _ _ H) T eq_refl (output_decl _ _ H _ _ _ T) P) as O.
    change (sfind v st = one 0) in O. rewrite O in X. discriminate.
  - intros ->. exact (WalkPorts.port d st H _ _ _ T K).
Qed.
Lemma guard p n g a q m k j e x :
  row_at cells p n = Some (eqn a (VExprCond e (RV.lit 1 1) (RV.lit 1 0))) ->
  row_at cells q m = Some (eqn k (VExprCond (node 2) (node a) (RV.lit 1 0))) ->
  row_at outputs 0 j = Some (eqn g (node k)) ->
  E e = value 1 (Z.b2z x) ->
  (DutTrace.signal st g 1 1 <-> rst st = true /\ x = true).
Proof.
  intros A K G V.
  assert (T : B a x).
  { apply (compute _ _ H _ _ _ _ _ _ A). unfold ev in V. unfold ev,RV.resize,RV.cast.
    cbn [evalExpr]. rewrite V. destruct x;reflexivity. }
  assert (U : B k (rst st && x)).
  { apply (compute _ _ H _ _ _ _ _ _ K).
    unfold ev,node,RV.resize,RV.cast. cbn [evalExpr].
    unfold PhysicalGuard.read in R,T. rewrite R,T. destruct (rst st),x;reflexivity. }
  rewrite (port_bit _ _ _ _ G U). apply andb_true_iff.
Qed.
Lemma both p n k e a x y :
  row_at cells p n = Some (eqn k (VExprBinOp VBinLAnd e (node a))) ->
  E e = value 1 (Z.b2z x) -> B a y -> B k (x && y).
Proof.
  intros T V A. apply (compute _ _ H _ _ _ _ _ _ T).
  unfold ev,node,RV.resize,RV.cast. cbn [evalExpr].
  unfold ev in V. unfold PhysicalGuard.read in A. rewrite V,A.
  destruct x,y;reflexivity.
Qed.
Lemma equal p n k a b pa na pb nb :
  row_at cells p n = Some (eqn k (VExprBinOp VBinEq (node a) (node b))) ->
  located pa na a 32 -> located pb nb b 32 ->
  B k (word st a =? word st b).
Proof.
  intros T A D. apply (compute _ _ H _ _ _ _ _ _ T).
  destruct (PhysicalPc.get _ _ H _ _ _ _ A) as [X V].
  destruct (PhysicalPc.get _ _ H _ _ _ _ D) as [Y W].
  unfold ev,node,RV.resize,RV.cast. cbn [evalExpr].
  unfold rd in V,W. rewrite V,W.
  change (value 1 (Z.land ((Z.b2z ((word st a mod 2^32) =? (word st b mod 2^32)) mod 2) mod 2) 1) =
          value 1 (Z.b2z (word st a =? word st b))).
  rewrite (Z.mod_small _ _ X),(Z.mod_small _ _ Y). destruct (_ =? _);reflexivity.
Qed.
Lemma head :
  diagnostic st 71 <->
  (rst st = true -> active st O = true -> seen st = true -> cur st O = expected st).
Proof.
  pose proof (both 302 824 173760 (tap_expr 1 (lane O)) 235474 _ _
    ltac:(vm_compute;reflexivity) (slot O ltac:(lia))
    (tap_bit _ _ H 235474 848 833 ltac:(vm_compute;auto))) as J.
  pose proof (guard 306 481 364026 359901 309 292 359902 142 (node 173760) _
     ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) J) as G.
  pose proof (equal 268 64 173761 130260 232939 267 632 846 973
     ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto)) as K.
  pose proof (port_bit 173761 143 364027 _ ltac:(vm_compute;reflexivity) K) as V.
  change ((DutTrace.signal st 364026 1 1 -> DutTrace.signal st 364027 1 1) <-> (rst st = true -> active st O = true -> seen st = true -> cur st O = expected st)).
  rewrite G,V,Z.eqb_eq,live,!andb_true_iff.
  change ((rst st = true /\ (rst st = true /\ active st O = true) /\ seen st = true ->
    cur st O = expected st) <-> (rst st = true -> active st O = true -> seen st = true -> cur st O = expected st)). tauto.
Qed.
End Circuit.
End ContGate.
