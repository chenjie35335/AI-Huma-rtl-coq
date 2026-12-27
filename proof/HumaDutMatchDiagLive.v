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

From Huma Require Import HumaDutReadZero HumaDutPc HumaDutFetchLine.
Import Bus Pack Select ReadZero.
From Huma Require Import HumaDutDest HumaDutFtqPcIndex HumaDutReadBank HumaDutCapture HumaDutCapture0 HumaDutEdge HumaDutEdgeRetire.
Import FtqPcIndex.
From Huma Require Import HumaDutMatchFtqPorts HumaDutMatchFtqRead HumaDutMatchFtq
  HumaDutMatchFtqView HumaDutMatchPort HumaDutStqPack HumaDutStq HumaDutMatchFtqLogic
  HumaDutMatchDiag HumaDutPtwNextHit HumaDutTvec.
Import MatchFtqPorts MatchFtqRead MatchDiag.
Module MatchDiagLive.
Definition valid st i := pick st 1 (gate i) = 1.
Definition lanes st i := pick st 8 (field i 386).
Definition lane_bit x l := Z.shiftr x l mod 2^1.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation G := (good d st).
Lemma port j k g x :
  row_at outputs 0 j = Some (eqn g (node k)) ->
  0<=x<2^1 -> rd d st k = value 1 x ->
  (DutTrace.signal st g 1 1 <-> x=1).
Proof.
  intros T X R.
  pose proof (NS.driver_value _ _ _ _ _ _ _ (expose _ _ H)
    T eq_refl (output_decl _ _ H _ _ _ T) (resize_same d st 1 (node k) x ltac:(lia) X R)) as V.
  change (sfind g st = value 1 x) in V. unfold DutTrace.signal. rewrite V.
  split; [intros [_ E];now inversion E|intros ->;split;[lia|reflexivity]].
Qed.
Lemma guard i n z x : (i<8)%nat -> output_pair i n z ->
  0<=x<2^1 -> rd d st (id z) = value 1 x ->
  (DutTrace.guarded st (report i n) <-> (valid st i -> x=1)).
Proof.
  intros I [P Q] X R. destruct (cert _ I) as (T&_&_&_&_&_&_&_&A&_).
  destruct (good_tap d st H 1 _ ltac:(lia) T) as [Y V].
  assert (Z:rd d st (id (en (row i))) = value 1 (pick st 1 (gate i))).
  { apply (compute _ _ H _ _ _ _ _ _ A).
    unfold ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in V. rewrite V.
    change (0<=pick st 1 (gate i)<2) in Y.
    assert (pick st 1 (gate i)=0 \/ pick st 1 (gate i)=1) as [-> | ->] by lia;reflexivity. }
  unfold DutTrace.guarded,valid. now rewrite (port _ _ _ _ P Y Z),(port _ _ _ _ Q X R).
Qed.
Lemma offset i : (i<8)%nat -> G 3 (idx i) (lane st i).
Proof.
  intro I. exact (good_tap _ _ H 3 _ ltac:(lia) (proj1 (proj2 (MatchFtqPorts.cert _ I)))).
Qed.
Lemma shift a b z l :
  G 8 a z -> G 3 b l ->
  ev d st (RV.resize 1 (VExprBinOp VBinShr a (VExprBinOp VBinMul b (RV.num 1)))) = value 1 (lane_bit z l).
Proof.
  intros [B A] [I E]. unfold ev,RV.resize,RV.cast,lane_bit in *. cbn [evalExpr sfbits]. rewrite A,E.
  change (Sret (HMapBits (szBAnd
    (szCastV (Build_SZ 1 32 false)
      (Build_SZ (Z.shiftr (z mod 2^8) (((l mod 2^3)*1) mod 2^32)) (8*1) false))
    (Build_SZ (2^1-1) 1 false))) = value 1 (Z.shiftr z l mod 2^1)).
  rewrite (Z.mod_small _ _ B), (Z.mod_small _ _ I), (Z.mod_small (l*1) (2^32) ltac:(lia)),
    Z.mul_1_r,trunc by lia. rewrite Pack.mask by (try lia;apply Z.mod_pos_bound;lia). reflexivity.
Qed.
Theorem live_iff i : (i<8)%nat ->
  (DutTrace.guarded st (report i 0) <-> (valid st i -> lane_bit (lanes st i) (lane st i)=1)).
Proof.
  intro I. destruct (cert _ I) as (_&F&_&_&_&_&_&_&_&A&_&_&_&_&P&_).
  apply (guard _ _ _ _ I P);[apply Z.mod_pos_bound;lia|].
  exact (compute _ _ H _ _ _ _ _ _ A (shift _ _ _ _ (good_tap _ _ H 8 _ ltac:(lia) F) (offset _ I))).
Qed.
End Run.
End MatchDiagLive.
