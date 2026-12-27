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
From Huma Require Import HumaDutExAlu HumaDutExAluTree HumaDutExMulMask HumaDutExMulWinner HumaDutArbMerge.
Module ExAluLogic.
Import ExAlu ExAluTree.
Record port := Port { sel:link; imm:link; src:link; out:link }.
Definition port_ok p :=
  atwidth (sel p) 1 /\ atwidth (imm p) 32 /\ atwidth (src p) 32 /\
  drives (out p) 32 (VExprCond (op (sel p)) (op (imm p)) (op (src p))).
Definition ct ctl i := ReadZero.t ctl 36 i.
Definition test ctl i := tap_expr 1 (ct ctl i).
Definition ctlbit st ctl i := signal st (ct ctl i).
Definition branch ctl i k a b := proper 1 (ct ctl i) /\ atwidth a 32 /\
  drives k 32 (VExprCond (test ctl i) (op a) (op b)).
Record side := Side { calc:link; gate:link }.
Definition side_ok ctl a b c i s :=
  binary c (calc s) a b /\ proper 1 (ct ctl i) /\
  drives (gate s) 32 (VExprCond (test ctl i) (op (calc s)) (RV.lit 32 0)).
Record unit := Unit {
  ctrl:link; pa:port; pb:port; bitmask:link; raw:link; inv:link; lg:link;
  land:side; lor:side; lxor:side; pair:link; final:link }.
Definition wired u := let ctl := ctrl u in let a := out (pa u) in let b := lg u in
  port_ok (pa u) /\ port_ok (pb u) /\
  branch ctl 26 (raw u) (bitmask u) (out (pb u)) /\ branch ctl 27 b (inv u) (raw u) /\
  side_ok ctl a b AND 30 (land u) /\ side_ok ctl a b OR 29 (lor u) /\ side_ok ctl a b XOR 28 (lxor u) /\
  drives (pair u) 32 (VExprBinOp VBinBOr (op (gate (land u))) (op (gate (lor u)))) /\
  drives (final u) 32 (VExprBinOp VBinBOr (op (pair u)) (op (gate (lxor u)))) /\ atwidth (final u) 32.
Definition selected st u c :=
  let ctl:=ctrl u in
  flag st (id (sel (pa u)))=false /\ flag st (id (sel (pb u)))=false /\
  ctlbit st ctl 26=false /\ ctlbit st ctl 27=false /\
  ctlbit st ctl 30=(match c with AND => true | _ => false end) /\
  ctlbit st ctl 29=(match c with OR => true | _ => false end) /\
  ctlbit st ctl 28=(match c with XOR => true | _ => false end).
Definition val st p := word st (id (src p)).
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation G := (Select.good d st 32).
Lemma choose k t e f b x y : drives k 32 (VExprCond (tap_expr 1 t) e f) ->
  proper 1 t -> signal st t = b -> G e x -> G f y -> G (op k) (if b then x else y).
Proof.
  intros D T C [X A] [Y B]. pose proof (bit_value _ _ H t b T C) as V.
  assert (P:0<=(if b then x else y)<2^32) by (destruct b;assumption).
  split;[exact P|]. apply (Frame.compute _ _ H _ _ _ _ _ _ D).
  apply Pack.resize_same;[lia|exact P|]. unfold ev. cbn [evalExpr]. fold (ev d st).
  rewrite V,A,B. destruct b;reflexivity.
Qed.
Lemma read p : port_ok p -> flag st (id (sel p))=false -> G (op (out p)) (val st p).
Proof.
  intros (S & I & A & M) V. pose proof (tap_bit _ _ H _ _ _ S) as T. rewrite V in T.
  exact (LoadLogic.mux _ _ H _ _ _ 32 _ _ _ false _ _ M ltac:(lia) T
      (PhysicalPc.get _ _ H _ _ _ _ I) (PhysicalPc.get _ _ H _ _ _ _ A)).
Qed.
Lemma pick_false ctl i k a b y : branch ctl i k a b -> ctlbit st ctl i=false ->
  G (op b) y -> G (op k) y.
Proof.
  intros [S [A M]] V Q. exact (choose _ _ _ _ false _ _ M S V (PhysicalPc.get _ _ H _ _ _ _ A) Q).
Qed.
Lemma term ctl a b c i s x y cond :
  side_ok ctl a b c i s -> G (op a) x -> G (op b) y -> ctlbit st ctl i = cond ->
  G (op (gate s)) (if cond then result c x y else 0).
Proof.
  intros (D & T & M) A B V.
  exact (choose _ _ _ _ cond _ 0 M T V (evaluate _ _ H _ _ _ _ _ _ D A B) (conj (ltac:(lia):0<=0<2^32) eq_refl)).
Qed.
Theorem run u c : wired u -> selected st u c -> arithmetic c = false ->
  word st (id (final u)) = result c (val st (pa u)) (val st (pb u)).
Proof.
  intros (P & Q & R & S & U & V & W & D & E & F) (X & Y & I & J & C1 & C2 & C3) K.
  pose proof (read _ P X) as A.
  pose proof (pick_false _ _ _ _ _ _ S J (pick_false _ _ _ _ _ _ R I (read _ Q Y))) as B.
  pose proof (term _ _ _ _ _ _ _ _ _ U A B C1) as L.
  pose proof (term _ _ _ _ _ _ _ _ _ V A B C2) as M.
  pose proof (term _ _ _ _ _ _ _ _ _ W A B C3) as N.
  pose proof (ArbMerge.pair _ _ H _ _ _ _ _ D L M) as G1.
  pose proof (ArbMerge.pair _ _ H _ _ _ _ _ E G1 N) as G2.
  pose proof (ExMulWinner.read_word _ _ H _ _ _ F G2) as Z.
  destruct c;try discriminate;rewrite ?Z.lor_0_l,?Z.lor_0_r in Z;exact Z.
Qed.
End Run.
End ExAluLogic.
