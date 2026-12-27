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
From Huma Require Import HumaDutNpcDeepGate HumaDutNpcDeepRelay HumaDutExMulMask.
From Huma Require Import HumaDutNpcDeepPacket.
Module NpcDeepPartHold.
Import ReadZero ArbBus NpcDeepGate.
Record path := Path {
 channel:link; ready:link; checked:link; push:link; allowed:Z;
 act:link; busy:link; hold:link; pending:link; gated:link;
 slot:link; clear:link; live:link; enable:link;
 packet:link; kind_ff:link; load:link; incoming:bus; delayed:bus; corrected:bus }.
Definition kind p := t (channel p) 165 0.
Definition wired p :=
 proper 5 (kind p) /\ atwidth (ready p) 1 /\ (allowed p=81794 \/ allowed p=64) /\
 drives (checked p) 1 (VExprBinOp VBinShr (RV.lit 32 (allowed p))
   (VExprBinOp VBinMul (tap_expr 5 (kind p)) (RV.lit 32 1))) /\
 drives (push p) 1 (la (op (ready p)) (op (checked p))) /\
 atwidth (busy p) 1 /\
 drives (hold p) 1 (la (op (act p)) (op (busy p))) /\
 drives (pending p) 1 (VExprBinOp VBinLOr (op (hold p)) (op (push p))) /\
 drives (gated p) 1 (keep 1 (op (pending p))) /\
 saves (slot p) 1 (gated p) /\ atwidth (slot p) 1 /\ atwidth (clear p) 1 /\
 drives (live p) 1 (la (op (slot p)) (op (clear p))) /\ atwidth (enable p) 1 /\
 drives (act p) 1 (la (op (live p)) (op (enable p))).
Section Gates.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation B := (PhysicalGuard.read d st).
Local Notation F := (fun p => flag st (id p)).
Lemma fired p : wired p -> F (act p)=true -> F (slot p)=true.
Proof.
 intros (_&_&_&_&_&_&_&_&_&_&S&C&L&E&T).
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ L
    (tap_bit _ _ H _ _ _ S) (tap_bit _ _ H _ _ _ C)) as Y.
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ T Y (tap_bit _ _ H _ _ _ E)) as Z0.
 cbv beta. rewrite (ReadRoute.bit_value _ _ _ _ Z0),!andb_true_iff. tauto.
Qed.
Lemma back p : wired p -> F (pending p)=true -> F (push p)=false -> F (slot p)=true.
Proof.
 intro W. pose proof W as (_&_&_&_&E&A&C&L&_&_&_&_&_&_&T).
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ C
    (tap_bit _ _ H _ _ _ (width_of _ _ _ T)) (tap_bit _ _ H _ _ _ A)) as Y.
 pose proof (CsrIrq.lor _ _ H _ _ _ _ _ _ _ L Y (tap_bit _ _ H _ _ _ (width_of _ _ _ E))) as Z0.
 cbv beta. rewrite (ReadRoute.bit_value _ _ _ _ Z0). intros X D.
 rewrite D,orb_false_r,andb_true_iff in X. exact (fired p W (proj1 X)).
Qed.
Definition accepted st p:=pick st 5 (kind p).
Lemma pushed p : wired p -> F (push p)=true -> nonbranch (accepted st p).
Proof.
  intros (K & A & D & T & G & _).
  pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ G
    (tap_bit _ _ H _ _ _ A) (tap_bit _ _ H _ _ _ (width_of _ _ _ T))) as Y.
  cbv beta. rewrite (ReadRoute.bit_value _ _ _ _ Y),andb_true_iff. intros [_ Z0].
  assert (V:accepted st p = 0 \/ accepted st p = 2 -> B (id (checked p)) false).
  { intro E. apply (Frame.compute _ _ H _ _ _ _ _ _ T).
    destruct (good_tap d st H 5 _ ltac:(lia) K) as [_ J].
    unfold ev,RV.resize,RV.cast. cbn [evalExpr]. fold (ev d st). rewrite J.
    unfold accepted in E. destruct D as [D|D],E as [E|E];rewrite D,E;reflexivity. }
  split; intro W; pose proof (ReadRoute.bit_value _ _ _ _ (V ltac:(auto))) as Q;congruence.
Qed.
End Gates.
Theorem previous start env snapshots j p :
 DutTrace.legal start env snapshots (S j) -> wired p ->
 let st:=fst(snapshots j) in let after:=fst(snapshots (S j)) in
 flag after (id (slot p))=true ->
 DutTrace.signal (env j) reset_n_id 1 1 /\ flag st (id (pending p))=true.
Proof.
 intros L W st after S.
 destruct (DutEdge.at_edge _ _ _ _ L) as [f [F U]].
  pose proof (DutEdge.previous _ _ _ _ L) as K.
  destruct (DutInput.at_edge _ _ _ _ K) as [g [G [J _]]].
  destruct (RobCapacity.reset_value _ _ _ _ K) as [b R].
  pose proof (tap_bit _ _ G _ _ _ (width_of _ _ _ (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 W)))))))))) as B.
  pose proof W as W0.
  destruct W0 as (_&_&_&_&_&_&_&_&M&P&_).
  pose proof (masked_value g st G _ 1 _ b (Z.b2z (flag st (id (pending p)))) M ltac:(lia)
    ltac:(destruct (flag st (id (pending p)));cbn;lia)
    (eq_trans (J _ _ _ Retire.reset_row) (proj2 R)) B) as Y.
  change (flag after (id (slot p))=true) in S.
  unfold after,flag,word in S. rewrite (EdgeRetire.capture _ _ _ _ _ _ _ _ _ _ F U P (width_of _ _ _ M) ltac:(lia)) in S.
  unfold st in Y.   rewrite (proj1 (typed _ _ G _ _ _ _ (width_of _ _ _ M))) in Y.
  change (sfind (id (gated p)) st = value 1 (if b then Z.b2z (flag st (id (pending p))) else 0)) in Y.
  unfold st in Y.   rewrite Y in S. destruct b;[|discriminate]. split;[exact (R)|].
  assert (E:flag st (id (pending p))=true) by (unfold st;destruct (flag (fst (snapshots j)) (id (pending p)));[reflexivity|discriminate]).
 exact E.
Qed.
End NpcDeepPartHold.
