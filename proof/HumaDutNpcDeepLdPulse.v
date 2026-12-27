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
From Huma Require Import HumaDutNpcDeepLdLine HumaDutStq.
From Huma Require Import HumaDutResultCheck.
Module NpcDeepLdPulse.
Import ReadZero NpcDeepLdLine.
Record path := Path {
  channel:link; ready:link; checked:link; push:link; allowed:Z;
  active:link; inv:link; plus:link; mask:link;
  idle:link; consume:link; blocked:link; hold:link; pending:link; gated:link;
  slot:link; clear:link; live:link; enable:link }.
Definition p0:=Path (L 22774 454 401) (L 53007 508 183) (L 53008 456 566) (L 53009 510 838) 8 (L 53001 296 106) (L 53250 297 133) (L 53251 301 471) (L 53252 305 189) (L 53345 297 134) (L 53344 308 13) (L 53010 312 227) (L 53011 320 150) (L 53012 511 787) (L 329508 513 920) (L 236412 849 440) (L 53168 288 67) (L 52998 295 50) (L 53000 110 388).
Definition p1:=Path (L 22613 439 518) (L 52987 508 150) (L 52988 442 498) (L 52989 510 805) 8 (L 52981 296 105) (L 53246 297 66) (L 53247 301 398) (L 53248 305 116) (L 53341 297 67) (L 53340 308 12) (L 52990 312 225) (L 52991 320 148) (L 52992 511 754) (L 329513 513 887) (L 236383 849 411) (L 53168 288 67) (L 52978 295 49) (L 52980 110 387).
Definition p2:=Path (L 22454 418 55) (L 52967 508 117) (L 52968 419 922) (L 52969 510 772) 8 (L 52961 296 104) (L 53243 296 1024) (L 53244 301 325) (L 53245 305 43) (L 53337 297 0) (L 53335 308 11) (L 52970 312 223) (L 52971 320 146) (L 52972 511 721) (L 329516 513 854) (L 236354 849 382) (L 53168 288 67) (L 52958 295 48) (L 52960 110 386).
Definition p3:=Path (L 22296 395 32) (L 52947 508 83) (L 52948 402 552) (L 52949 510 738) 8 (L 52940 296 103) (L 53239 296 957) (L 53240 301 252) (L 53241 304 371) (L 53332 296 958) (L 53331 307 230) (L 52950 312 157) (L 52951 320 80) (L 52952 511 687) (L 329547 513 756) (L 236325 849 353) (L 53168 288 67) (L 52937 295 47) (L 52939 110 385).

Definition kind p := t (channel p) 165 0.
Definition accepted st p := pick st 5 (kind p).
Definition nonbranch v := v <> 0 /\ v <> 2.
Definition wired p :=
  proper 5 (kind p) /\ atwidth (ready p) 1 /\ allowed p=8 /\
  drives (checked p) 1 (VExprBinOp VBinShr (RV.lit 32 (allowed p))
    (VExprBinOp VBinMul (tap_expr 5 (kind p)) (RV.lit 32 1))) /\
  drives (push p) 1 (la (op (ready p)) (op (checked p))) /\
  ExAluWinner.gate (active p) (inv p) (plus p) (mask p) /\
  drives (idle p) 1 (VExprUniOp VUniNot (op (active p))) /\
  drives (consume p) 1 (VExprBinOp VBinLOr (op (idle p)) (op (mask p))) /\
  drives (blocked p) 1 (VExprUniOp VUniNot (op (consume p))) /\
  drives (hold p) 1 (la (op (active p)) (op (blocked p))) /\
  drives (pending p) 1 (VExprBinOp VBinLOr (op (hold p)) (op (push p))) /\
  drives (gated p) 1 (keep 1 (op (pending p))) /\
  saves (slot p) 1 (gated p) /\ atwidth (slot p) 1 /\ atwidth (clear p) 1 /\
  drives (live p) 1 (la (op (slot p)) (op (clear p))) /\ atwidth (enable p) 1 /\
  drives (active p) 1 (la (op (live p)) (op (enable p))).
Definition rel r p:=Stq.id (ok r)=id (active p) /\ wired p.
Definition route r:=if Stq.id (ok r)=?53001 then p0 else if Stq.id (ok r)=?52981 then p1 else if Stq.id (ok r)=?52961 then p2 else p3.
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
 atw_b f (channel p) 165 && atw_b f (ready p) 1 && (allowed p =? 8) &&
  drives_b f (checked p) 1 (VExprBinOp VBinShr (RV.lit 32 (allowed p))
    (VExprBinOp VBinMul (tap_expr 5 (kind p)) (RV.lit 32 1))) &&
  drives_b f (push p) 1 (la (op (ready p)) (op (checked p))) &&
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

Local Lemma sound ps p : check (ResultCheck.cache ps) p=true -> wired p.
Proof.
  unfold check. rewrite !andb_true_iff.
  intro H. repeat match goal with H : _ /\ _ |- _ => destruct H end.
  unfold wired. split.
  { split;[match goal with H:atw_b _ (channel p) 165=true |- _ => exact (ResultCheck.atw_ok _ _ _ H) end|cbn;lia]. }
  unfold ExAluWinner.gate. repeat apply conj.
  all: match goal with
  | H: (allowed ?r =? 8)=true |- allowed ?r = 8 => exact (proj1 (Z.eqb_eq _ _) H)
  | H: atw_b _ ?r ?w=true |- atwidth ?r ?w => exact (ResultCheck.atw_ok _ _ _ H)
  | H: drives_b _ ?r ?w ?e=true |- drives ?r ?w ?e => exact (ResultCheck.drives_ok _ _ _ _ H)
  | H: saves_b _ ?r ?w ?x=true |- saves ?r ?w ?x => exact (saves_ok _ _ _ _ H)
  end.
Qed.
Local Definition page_mask := Eval vm_compute in
 map (fun n=>existsb (Nat.eqb n) [110;288;295;296;297;301;304;305;307;308;312;320;395;402;418;419;439;442;454;456;508;510;511;513;849]%nat) (seq 0 850).
Local Lemma tested : let f:=ResultCheck.cache page_mask in
 forallb (fun r=>check f (route r)) ports=true.
Proof. vm_compute;reflexivity. Qed.
Lemma linked r: In r ports -> rel r (route r).
Proof.
 intro I. split.
 - destruct I as [<-|[<-|[<-|[<-|[]]]]];reflexivity.
 - exact (sound _ _ (proj1 (forallb_forall _ _) tested r I)).
Qed.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation B := (PhysicalGuard.read d st).
Local Notation F := (fun p => flag st (id p)).
Lemma fired p : wired p -> F (active p)=true -> F (slot p)=true.
Proof.
  intros (_&_&_&_&_&_&_&_&_&_&_&_&_&S&C&L&E&T).
  pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ L
    (tap_bit _ _ H _ _ _ S) (tap_bit _ _ H _ _ _ C)) as Y.
  pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ T Y (tap_bit _ _ H _ _ _ E)) as Z0.
  cbv beta. rewrite (ReadRoute.bit_value _ _ _ _ Z0),!andb_true_iff. tauto.
Qed.
Lemma fresh p : wired p -> B (id (pending p)) (F (push p)).
Proof.
  intros (_&_&_&_&D&G&N&C&T&Y&V&_).
  pose proof (tap_bit _ _ H _ _ _ (proj1 G)) as A.
  pose proof (tap_bit _ _ H _ _ _ (width_of _ _ _ D)) as U.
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
  DutTrace.legal start env snapshots (S j) -> wired p ->
  let st:=fst (snapshots j) in let after:=fst (snapshots (S j)) in
  flag after (id (active p))=true ->
  DutTrace.signal (env j) reset_n_id 1 1 /\
  flag st (id (push p))=true.
Proof.
  intros L W st after X. destruct (Frame.at_edge _ _ _ _ L) as [a A].
  pose proof (fired _ _ A p W X) as S.
  destruct (DutEdge.at_edge _ _ _ _ L) as [f [F U]].
  pose proof (DutEdge.previous _ _ _ _ L) as K.
  destruct (DutInput.at_edge _ _ _ _ K) as [g [G [J _]]].
  destruct (RobCapacity.reset_value _ _ _ _ K) as [b R].
  pose proof (fresh g st G p W) as B.
  pose proof W as W0.
  destruct W0 as (_&_&_&_&_&_&_&_&_&_&_&M&P&_).
  pose proof (masked_value g st G _ 1 _ b (Z.b2z (flag st (id (push p)))) M ltac:(lia)
    ltac:(destruct (flag st (id (push p)));cbn;lia)
    (eq_trans (J _ _ _ Retire.reset_row) (proj2 R)) B) as Y.
  change (flag after (id (slot p))=true) in S.
  unfold after,flag,word in S. rewrite (EdgeRetire.capture _ _ _ _ _ _ _ _ _ _ F U P (width_of _ _ _ M) ltac:(lia)) in S.
  unfold st in Y.   rewrite (proj1 (typed _ _ G _ _ _ _ (width_of _ _ _ M))) in Y.
  change (sfind (id (gated p)) st = value 1 (if b then Z.b2z (flag st (id (push p))) else 0)) in Y.
  unfold st in Y.   rewrite Y in S. destruct b;[|discriminate]. split;[exact R|].
  assert (E:flag st (id (push p))=true) by (unfold st;destruct (flag (fst (snapshots j)) (id (push p)));[reflexivity|discriminate]).
  exact E.
Qed.
End NpcDeepLdPulse.
