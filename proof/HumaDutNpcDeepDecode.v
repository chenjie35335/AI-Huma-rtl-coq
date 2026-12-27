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
From Huma Require Import HumaDutLoadCore HumaDutLoadDecode.
From Huma Require Import HumaDutLoadAddress.
Import LoadLogic.
From Huma Require Import HumaDutResult HumaDutDest HumaDutCsrIrq HumaDutReadRoute.
Import Result.
From Huma Require Import HumaDutReclaim HumaDutEdgeRetire.
From Huma Require Import HumaDutRobFlags HumaDutPriority HumaDutIrqWindow HumaDutEdge
 HumaDutRobDoneBase.
Import Done.
From Huma Require Import HumaDutRobDoneWinner HumaDutRobDoneGrant HumaDutRobDoneHead
 HumaDutRobDoneCursor HumaDutRobDoneCapacity HumaDutInput HumaDutRetire HumaDutWbBase.
From Huma Require Import HumaDutRobDoneExecute HumaDutRobDoneIssueData HumaDutNpcNextPacket HumaDutRobDoneIssue
 HumaDutNpcNextHistory HumaDutNpcNextOrigin HumaDutNpcNextPort HumaDutNpcNextLife
 HumaDutNpcNextProducer HumaDutWbRobRetained HumaDutStqWrite HumaDutArbBus HumaDutCapture HumaDutMatchExtract.
From Huma Require Import HumaDutNpcDeepLaunch HumaDutNpcNextBru HumaDutNpcNextCond.
From Huma Require Import HumaDutReadZero HumaDutExAluWinner HumaDutPrfEdge HumaDutPc.
From Huma Require Import HumaDutNpcNextDirect HumaDutNpcNextIndirect HumaDutNpcNextField HumaDutNpcNextImm
  HumaDutStatusBits HumaDutExMulProduct HumaDutLoadHistory HumaDutPclenDecode HumaDutPclenIdu HumaDutMatchDecodeBus.
From Huma Require Import HumaDutNpcDeepFormats HumaDutNpcDeepVector HumaDutArb HumaDutArbGate
  HumaDutStqFastTypeTree HumaDutStqFastTypePins HumaDutStqFastTypeGate HumaDutStqFastTypeEval
  HumaDutGprPositiveBit HumaDutMatchFtqLogic.
Module NpcDeepDecode.
Import ReadZero ArbBus NpcDeepFormats NpcDeepVector.
Record pins := Pins { a0:link; a1:link; a2:link; a3:link; a4:link; a5:link; a6:link;
  b1:link; b2:link; b3:link; b4:link; b5:link; b6:link; imm:link }.
Definition mask x e := VExprBinOp VBinBAnd x (Arb.fill e).
Definition gate l v i b := drives l 32 (mask (expr b) (tap_expr 1 (t v 22 i))).
Definition pair l a b := drives l 32 (VExprBinOp VBinBOr (op a) (op b)).
Definition circuit p v q fault :=
  gate (a0 p) v 0 (fmt0 q) /\ gate (a1 p) v 1 (fmt1 q) /\ gate (a2 p) v 2 (fmt2 q) /\
  gate (a3 p) v 3 (fmt3 q) /\ gate (a4 p) v 4 (fmt4 q) /\ gate (a5 p) v 5 (fmt5 q) /\
  gate (a6 p) v 6 (fmt6 q) /\
  pair (b1 p) (a0 p) (a1 p) /\ pair (b2 p) (b1 p) (a2 p) /\ pair (b3 p) (b2 p) (a3 p) /\
  pair (b4 p) (b3 p) (a4 p) /\ pair (b5 p) (b4 p) (a5 p) /\ pair (b6 p) (b5 p) (a6 p) /\
  drives (imm p) 32 (mask (op (b6 p)) (op fault)).
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation G := (Select.good d st 32).
Lemma masked l a x e b : drives l 32 (mask a e) -> G a x ->
  ev d st e = value 1 (Z.b2z b) -> G (op l) (if b then x else 0).
Proof.
  intros T [B X] M. pose proof (ArbGate.expand _ _ _ _ M) as Y.
  assert (R:0<=(if b then x else 0)<2^32) by (destruct b;lia).
  split;[exact R|]. apply (Frame.compute _ _ H _ _ _ _ _ _ T).
  apply Pack.resize_same;[lia|exact R|].
  unfold ev,mask. cbn [evalExpr]. fold (ev d st). rewrite X,Y.
  change (Sret (HMapBits (szBAnd (Build_SZ x 32 false)
    (Build_SZ (if b then 2^32-1 else 0) 32 false))) = value 32 (if b then x else 0)).
  destruct b.
  - rewrite (Pack.mask 32 _ ltac:(lia) B). reflexivity.
  - unfold szBAnd,szNorm,szNormZ. cbn [zof szof snof].
    rewrite Z.max_id,!Z.mod_0_l,Z.land_0_r by (apply Z.pow_nonzero;lia). reflexivity.
Qed.
Lemma merge l a b x y : pair l a b -> G (op a) x -> G (op b) y -> G (op l) (Z.lor x y).
Proof.
  intros T X Y. exact (MatchFtqBus.wiring _ _ H _ _ _ _ _ _ T ltac:(lia)
    (MatchFtqBus.set_bits _ _ 32 ltac:(lia) _ _ _ _ X Y)).
Qed.
Lemma selected v k i : atwidth v 22 -> observe (word st (id v))=observe (ctrl k) ->
  0<=i<7 \/ i=10 \/ 17<=i<22 ->
  ev d st (tap_expr 1 (t v 22 i))=value 1 (Z.b2z (Z.testbit (ctrl k) i)).
Proof.
  intros W E I. apply (GprPositiveBit.tap _ _ H v 22 i _ W ltac:(lia) ltac:(lia)).
  assert (M:Z.testbit 4189951 i=true).
  { assert (R: i=Z.of_nat (Z.to_nat i)) by lia. rewrite R. remember (Z.to_nat i) as n.
    do 22 (destruct n;[first [reflexivity|lia]|]);lia. }
  apply (f_equal (fun x=>Z.testbit x i)) in E. cbv beta in E. unfold observe in E.
  rewrite !Z.land_spec,M,!andb_true_r in E. exact E.
Qed.
Definition immediate k q :=
  if k=?99 then NpcNextDirect.offset_b (insn st q)
  else if k=?103 then NpcNextIndirect.immediate (insn st q)
  else NpcNextDirect.offset_j (insn st q).
Lemma decode p v q f k : circuit p v q f -> atwidth q 43 -> atwidth v 22 ->
  observe (word st (id v))=observe (ctrl k) -> legal k -> PhysicalGuard.read d st (id f) true ->
  word st (id (imm p))=immediate k q.
Proof.
  intros (A & B & C & D & E & F & G0 & P & R & S & T & U & V & Y) W Z0 Obs K X.
  destruct (shapes _ W) as (A0 & B0 & C0 & D0 & E0 & F0 & G1).
  pose proof (masked _ _ _ _ _ A (evaluate _ _ _ H A0) (selected _ _ 0 Z0 Obs ltac:(lia))) as M0.
  pose proof (masked _ _ _ _ _ B (evaluate _ _ _ H B0) (selected _ _ 1 Z0 Obs ltac:(lia))) as M1.
  pose proof (masked _ _ _ _ _ C (evaluate _ _ _ H C0) (selected _ _ 2 Z0 Obs ltac:(lia))) as M2.
  pose proof (masked _ _ _ _ _ D (evaluate _ _ _ H D0) (selected _ _ 3 Z0 Obs ltac:(lia))) as M3.
  pose proof (masked _ _ _ _ _ E (evaluate _ _ _ H E0) (selected _ _ 4 Z0 Obs ltac:(lia))) as M4.
  pose proof (masked _ _ _ _ _ F (evaluate _ _ _ H F0) (selected _ _ 5 Z0 Obs ltac:(lia))) as M5.
  pose proof (masked _ _ _ _ _ G0 (evaluate _ _ _ H G1) (selected _ _ 6 Z0 Obs ltac:(lia))) as M6.
  pose proof (merge _ _ _ _ _ P M0 M1) as N1.
  pose proof (merge _ _ _ _ _ R N1 M2) as N2.
  pose proof (merge _ _ _ _ _ S N2 M3) as N3.
  pose proof (merge _ _ _ _ _ T N3 M4) as N4.
  pose proof (merge _ _ _ _ _ U N4 M5) as N5.
  pose proof (merge _ _ _ _ _ V N5 M6) as N6.
  rewrite (MatchFtqBus.same d st _ _ _ (masked _ _ _ _ true Y N6 X)).
  destruct K as [->|[->| ->]].
  - change ((Z.lor (Z.lor (Z.lor (Z.lor (Z.lor (Z.lor 0 0) 0) (val st (fmt3 q))) 0) 0) 0) = NpcNextDirect.offset_b (insn st q)).
    rewrite ?Z.lor_0_l,?Z.lor_0_r. apply NpcDeepFormats.branch.
  - change ((Z.lor (Z.lor (Z.lor (Z.lor (Z.lor (Z.lor 0 0) (val st (fmt2 q))) 0) 0) 0) 0) = NpcNextIndirect.immediate (insn st q)).
    rewrite ?Z.lor_0_l,?Z.lor_0_r. apply NpcDeepFormats.indirect.
  - change ((Z.lor (Z.lor (Z.lor (Z.lor (Z.lor (Z.lor 0 (val st (fmt1 q))) 0) 0) 0) 0) 0) = NpcNextDirect.offset_j (insn st q)).
    rewrite ?Z.lor_0_l,?Z.lor_0_r. apply NpcDeepFormats.jump.
Qed.
End Run.
End NpcDeepDecode.
