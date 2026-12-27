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
From Huma Require Import HumaDutNpcDeepGate HumaDutMatchDecodeBus.
From Huma Require Import HumaDutResultCheck.
Module StqFastTypeQBPayloadFire.
Import ReadZero NpcDeepGate.
Definition connected p :=
 atwidth (push p) 1 /\
  ExAluWinner.gate (active p) (inv p) (plus p) (mask p) /\
  drives (idle p) 1 (VExprUniOp VUniNot (op (active p))) /\
  drives (consume p) 1 (VExprBinOp VBinLOr (op (idle p)) (op (mask p))) /\
  drives (blocked p) 1 (VExprUniOp VUniNot (op (consume p))) /\
  drives (hold p) 1 (la (op (active p)) (op (blocked p))) /\
  drives (pending p) 1 (VExprBinOp VBinLOr (op (hold p)) (op (push p))) /\
  drives (gated p) 1 (keep 1 (op (pending p))) /\
  saves (slot p) 1 (gated p) /\ atwidth (slot p) 1 /\ atwidth (clear p) 1 /\
  drives (live p) 1 (la (op (slot p)) (op (clear p))) /\ atwidth (enable p) 1 /\
  drives (active p) 1 (la (op (live p)) (op (enable p))) .

Local Definition port r := Result.P (id r) (ReadZero.page r) (idx r).
Local Definition atw_b f r := ResultCheck.atw_b f (port r).
Local Definition drives_b f r := ResultCheck.drives_b f (port r).
Local Definition saves_b (f:ResultCheck.lookup_fn) r w t :=
  match f (ReadZero.page r) (idx r) with
  | Some (RV.Eqn j u true None e) =>
    (j =? id r) && (u =? w) && ResultCheck.same e (RV.resize w (op t))
  | _ => false end.
Local Lemma saves_ok ps r w t :
  saves_b (ResultCheck.cache ps) r w t=true -> saves r w t.
Proof.
  unfold saves_b,saves. rewrite ResultCheck.cache_ok.
  destruct (row_at cells _ _) as [[j u [] [a|] y]|];try discriminate.
  rewrite !andb_true_iff,!Z.eqb_eq. intros [[-> ->] X].
  now rewrite (ResultCheck.sound _ _ X).
Qed.
Local Definition check f p :=
 atw_b f (push p) 1 &&
  atw_b f (active p) 1 &&
  drives_b f (inv p) 1 (VExprUniOp VUniNeg (RV.resize 1 (op (active p)))) &&
  drives_b f (plus p) 1 (VExprBinOp VBinAdd (op (inv p)) (RV.lit 1 1)) &&
  drives_b f (mask p) 1 (VExprBinOp VBinBAnd (op (active p)) (op (plus p))) &&
  drives_b f (idle p) 1 (VExprUniOp VUniNot (op (active p))) &&
  drives_b f (consume p) 1 (VExprBinOp VBinLOr (op (idle p)) (op (mask p))) &&
  drives_b f (blocked p) 1 (VExprUniOp VUniNot (op (consume p))) &&
  drives_b f (hold p) 1 (la (op (active p)) (op (blocked p))) &&
  drives_b f (pending p) 1 (VExprBinOp VBinLOr (op (hold p)) (op (push p))) &&
  drives_b f (gated p) 1 (keep 1 (op (pending p))) &&
  saves_b f (slot p) 1 (gated p) && atw_b f (slot p) 1 && atw_b f (clear p) 1 &&
  drives_b f (live p) 1 (la (op (slot p)) (op (clear p))) && atw_b f (enable p) 1 &&
  drives_b f (active p) 1 (la (op (live p)) (op (enable p))) .

Local Lemma sound ps p : check (ResultCheck.cache ps) p=true -> connected p.
Proof.
  unfold check. rewrite !andb_true_iff.
  intro H. repeat match goal with H : _ /\ _ |- _ => destruct H end.
  unfold connected,ExAluWinner.gate. repeat apply conj.
  all: match goal with
  | H: atw_b _ ?r ?w=true |- atwidth ?r ?w => exact (ResultCheck.atw_ok _ _ _ H)
  | H: drives_b _ ?r ?w ?e=true |- drives ?r ?w ?e => exact (ResultCheck.drives_ok _ _ _ _ H)
  | H: saves_b _ ?r ?w ?x=true |- saves ?r ?w ?x => exact (saves_ok _ _ _ _ H)
  end.
Qed.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation B := (PhysicalGuard.read d st).
Local Notation F := (fun p => flag st (id p)).
Lemma fired p : connected p -> F (active p)=true -> F (slot p)=true.
Proof.
  intros (_&_&_&_&_&_&_&_&_&S&C&L&E&T).
  pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ L
    (tap_bit _ _ H _ _ _ S) (tap_bit _ _ H _ _ _ C)) as Y.
  pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ T Y (tap_bit _ _ H _ _ _ E)) as Z0.
  cbv beta. rewrite (ReadRoute.bit_value _ _ _ _ Z0),!andb_true_iff. tauto.
Qed.
Lemma fresh p : connected p -> B (id (pending p)) (F (push p)).
Proof.
  intros (D&G&N&C&T&Y&V&_).
  pose proof (tap_bit _ _ H _ _ _ (proj1 G)) as A.
  pose proof (tap_bit _ _ H _ _ _ D) as U.
  pose proof (RobGrant.logical_not _ _ H _ _ _ _ _ N A) as Q.
  assert (S:B (id (mask p)) (F (active p))).
  { destruct (flag st (id (active p))) eqn:E.
    - exact (ExAluWinner.permit _ _ H _ _ _ _ G E).
    - destruct G as (_&_&P&M).
      exact (gate_and _ _ H _ _ _ _ _ _ _ M A (tap_bit _ _ H _ _ _ (width_of _ _ _ P))). }
  pose proof (CsrIrq.lor _ _ H _ _ _ _ _ _ _ C Q S) as L.
  pose proof (RobGrant.logical_not _ _ H _ _ _ _ _ T L) as R.
  pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ Y A R) as W.
  pose proof (CsrIrq.lor _ _ H _ _ _ _ _ _ _ V W U) as J.
  destruct (flag st (id (active p)));exact J.
Qed.
End Run.

Theorem previous start env snapshots j p :
  DutTrace.legal start env snapshots (S j) -> connected p ->
  let st:=fst (snapshots j) in let after:=fst (snapshots (S j)) in
  flag after (id (slot p))=true ->
  MatchDecodeBus.powered (env j)=true /\ flag st (id (push p))=true.
Proof.
  intros L W st after S.
  destruct (DutEdge.at_edge _ _ _ _ L) as [f [F U]].
  pose proof (DutEdge.previous _ _ _ _ L) as K.
  destruct (DutInput.at_edge _ _ _ _ K) as [g [G [J _]]].
  destruct (RobCapacity.reset_value _ _ _ _ K) as [b R].
  pose proof (fresh g st G p W) as B.
  pose proof W as W0.
  destruct W0 as (_&_&_&_&_&_&_&M&P&_).
  pose proof (masked_value g st G _ 1 _ b (Z.b2z (flag st (id (push p)))) M ltac:(lia)
    ltac:(destruct (flag st (id (push p)));cbn;lia)
    (eq_trans (J _ _ _ Retire.reset_row) (proj2 R)) B) as Y.
  change (flag after (id (slot p))=true) in S.
  unfold after,flag,word in S. rewrite (EdgeRetire.capture _ _ _ _ _ _ _ _ _ _ F U P (width_of _ _ _ M) ltac:(lia)) in S.
  unfold st in Y.   rewrite (proj1 (typed _ _ G _ _ _ _ (width_of _ _ _ M))) in Y.
  change (sfind (id (gated p)) st = value 1 (if b then Z.b2z (flag st (id (push p))) else 0)) in Y.
  unfold st in Y.   rewrite Y in S. destruct b;[|discriminate]. 
  split.
  - change (flag (env j) reset_n_id=true). unfold flag,word. rewrite (proj2 R). reflexivity.
  - unfold st in *. destruct (flag (fst (snapshots j)) (id (push p)));[reflexivity|discriminate].
Qed.
Definition p0:=Path (L 53027 508 216) (L 53027 508 216) (L 53028 402 663) (L 53029 510 871) 0 (L 53021 296 107) (L 53255 297 200) (L 53256 301 544) (L 53257 305 262) (L 53349 297 201) (L 53348 308 79) (L 53030 312 230) (L 53031 320 153) (L 53032 511 820) (L 329505 513 953) (L 236441 849 469) (L 53168 288 67) (L 53018 295 51) (L 53020 110 389) (L 53020 110 389) (L 53020 110 389).
Definition p1:=Path (L 53047 508 250) (L 53047 508 250) (L 53048 419 1037) (L 53049 510 905) 0 (L 53041 296 108) (L 53258 297 267) (L 53259 302 55) (L 53260 305 335) (L 53353 297 268) (L 53352 308 144) (L 53050 313 53) (L 53051 320 219) (L 53052 511 918) (L 329499 513 1051) (L 236470 849 498) (L 53168 288 67) (L 53038 295 52) (L 53040 110 390) (L 53040 110 390) (L 53040 110 390).
Definition p2:=Path (L 53067 508 283) (L 53067 508 283) (L 53068 442 616) (L 53069 510 938) 0 (L 53061 296 109) (L 53262 297 334) (L 53263 302 128) (L 53264 305 408) (L 53358 297 335) (L 53357 308 145) (L 53070 313 55) (L 53071 320 221) (L 53072 511 951) (L 329297 514 18) (L 236499 849 527) (L 53168 288 67) (L 53058 295 53) (L 53060 110 391) (L 53060 110 391) (L 53060 110 391).
Definition p3:=Path (L 53088 508 316) (L 53088 508 316) (L 53089 250 191) (L 53090 510 971) 0 (L 53081 296 110) (L 53266 297 401) (L 53267 302 201) (L 53268 305 481) (L 53362 297 402) (L 53361 308 212) (L 53091 313 444) (L 53092 320 417) (L 53093 511 984) (L 329292 514 51) (L 236528 849 556) (L 53168 288 67) (L 53078 295 54) (L 53080 110 392) (L 53080 110 392) (L 53080 110 392).
Definition p4:=Path (L 53109 508 350) (L 53109 508 350) (L 53110 269 548) (L 53111 510 1005) 0 (L 53102 296 111) (L 53270 297 537) (L 53271 302 342) (L 53272 306 59) (L 53366 297 538) (L 53365 308 346) (L 53112 313 704) (L 53113 322 161) (L 53114 511 1034) (L 329276 514 101) (L 236557 849 585) (L 53168 288 67) (L 53099 295 55) (L 53101 110 393) (L 53101 110 393) (L 53101 110 393).
Definition p5:=Path (L 53130 508 383) (L 53130 508 383) (L 53131 287 82) (L 53132 510 1038) 0 (L 53123 296 112) (L 53275 297 673) (L 53276 302 415) (L 53277 306 132) (L 53370 297 674) (L 53369 308 348) (L 53133 313 836) (L 53134 322 292) (L 53135 511 1067) (L 329270 514 134) (L 236615 849 643) (L 53168 288 67) (L 53120 295 56) (L 53122 110 394) (L 53122 110 394) (L 53122 110 394).
Local Definition pages := Eval vm_compute in
  let ps := [110;250;269;287;288;295;296;297;301;302;305;306;308;312;313;320;322;402;419;442;508;510;511;513;514;849]%nat in
  let zs := map Z.of_nat ps in
  map (fun n=>existsb (Z.eqb (Z.of_nat n)) zs) (seq 0 (S (fold_right Nat.max O ps))).
Lemma pins : connected p0 /\ connected p1 /\ connected p2 /\ connected p3 /\ connected p4 /\ connected p5.
Proof.
  assert (E:(let f:=ResultCheck.cache pages in
    check f p0 && check f p1 && check f p2 && check f p3 && check f p4 && check f p5)=true)
    by (vm_compute;reflexivity).
  cbv zeta in E. apply andb_prop in E as [E F]. apply andb_prop in E as [E G].
  apply andb_prop in E as [E D]. apply andb_prop in E as [E C]. apply andb_prop in E as [A B].
  exact (conj (sound _ _ A) (conj (sound _ _ B) (conj (sound _ _ C)
    (conj (sound _ _ D) (conj (sound _ _ G) (sound _ _ F)))))).
Qed.
End StqFastTypeQBPayloadFire.
