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
From Huma Require Import HumaDutMatchDiagLive.
Import MatchDiagLive.
Module MatchDiagVa.
Definition start_va st i := pick st 32 (field i 415).
Definition address st i := (start_va st i + lane st i * 4) mod 2^32.
Definition high x := bitSlice x 6 32.
Definition expected st i := word st (id (pc (row i))).
Definition fault_bit st i := pick st 1 (field i 394).
Definition rob_fault st i := pick st 1 (bad i).
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation G := (good d st).
Lemma compare i n z w a b x y :
  (i<8)%nat -> output_pair i n z -> drives z 1 (VExprBinOp VBinEq a b) -> G w a x -> G w b y ->
  (DutTrace.guarded st (report i n) <-> (valid st i -> x=y)).
Proof.
  intros I P A X Y. pose proof (PtwHit.equal _ _ H _ _ _ _ _ _ _ _ A X Y) as E.
  rewrite (guard _ _ H _ _ _ (Z.b2z (x =? y)) I P ltac:(destruct (x =? y);cbn;lia) E).
  destruct (x =? y) eqn:B;[apply Z.eqb_eq in B|apply Z.eqb_neq in B];cbn;intuition congruence.
Qed.
Lemma increment_value i : (i<8)%nat ->
  G 32 (increment i) (lane st i*4).
Proof.
  intro I. destruct (MatchDiagLive.offset _ _ H _ I) as [B A].
  split;[lia|]. unfold ev,increment,join,RV.cast. cbn [evalExpr]. unfold ev in A. rewrite A.
  change (0<=lane st i<8) in B.
  assert (K:lane st i=Z.of_nat (Z.to_nat (lane st i))) by lia.
  rewrite K. remember (Z.to_nat (lane st i)) as j. do 8 (destruct j;[reflexivity|]);lia.
Qed.
Lemma sum i : (i<8)%nat -> G 32 (op (va (row i))) (address st i).
Proof.
  intro I. destruct (cert _ I) as (_&_&_&T&_&_&_&_&_&_&A&_).
  destruct (good_tap _ _ H 32 _ ltac:(lia) T) as [X E].
  destruct (increment_value _ I) as [Y F]. unfold address,start_va.
  split; [apply Z.mod_pos_bound;lia|]. apply (compute _ _ H _ _ _ _ _ _ A).
  unfold ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in E,F. rewrite E,F.
  set (x:=pick st 32 (field i 415)) in *. set (y:=lane st i*4) in *.
  change (value 32 (Z.land (((x mod 2^32+y mod 2^32) mod 2^32) mod 2^32) (Z.ones 32))
          = value 32 ((x+y) mod 2^32)).
  rewrite Z.land_ones, !Z.mod_mod, (Z.mod_small _ _ X), (Z.mod_small _ _ Y) by lia. reflexivity.
Qed.
Theorem pc_iff i : (i<8)%nat ->
  (DutTrace.guarded st (report i 1) <-> (valid st i -> address st i = expected st i)).
Proof.
  intro I. destruct (cert _ I) as (_&_&_&_&_&_&_&T&_&_&_&A&_&_&_&P&_).
  exact (compare _ _ _ 32 _ _ _ _ I P A (sum _ I) (PhysicalPc.get _ _ H _ _ _ _ T)).
Qed.
Theorem line_iff i : (i<8)%nat ->
  (DutTrace.guarded st (report i 2) <-> (valid st i -> high (address st i) = pick st 26 (field i 421))).
Proof.
  intro I. destruct (cert _ I) as (_&_&_&_&T&_&F&_&_&_&_&_&A&_&_&_&P&_).
  pose proof (compare _ _ _ 26 _ _ _ _ I P A
    (good_tap _ _ H 26 _ ltac:(lia) F) (good_tap _ _ H 26 _ ltac:(lia) T)) as R.
  change (DutTrace.guarded st (report i 2) <->
    (valid st i -> high (word st (id (va (row i)))) = pick st 26 (field i 421))) in R.
  rewrite (MatchFtqBus.same _ _ _ _ _ (sum _ I)) in R. exact R.
Qed.
Theorem fault_iff i : (i<8)%nat ->
  (DutTrace.guarded st (report i 3) <-> (valid st i -> fault_bit st i = rob_fault st i)).
Proof.
  intro I. destruct (cert _ I) as (_&_&T&_&_&F&_&_&_&_&_&_&_&A&_&_&_&P).
  exact (compare _ _ _ 1 _ _ _ _ I P A
    (good_tap _ _ H 1 _ ltac:(lia) T) (good_tap _ _ H 1 _ ltac:(lia) F)).
Qed.
End Run.
End MatchDiagVa.
