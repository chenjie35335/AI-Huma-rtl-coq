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
From Huma Require Import HumaDutLdEnable HumaDutPriority.
Import LdEnable.
From Huma Require Import HumaDutLdTrace HumaDutCommit HumaDutCsrEvent HumaDutLoadHistory
  HumaDutLoadFetch HumaDutLoadDecode HumaDutLoadAddress HumaDutNpcFetch.
Import LoadLogic.
From Huma Require Import HumaDutReadTree HumaDutReadRoute HumaDutReadZero.
From Huma Require Import HumaDutPc. Import PhysicalPc.
From Huma Require Import HumaDutLdClass HumaDutResultRd.
From Huma Require Import HumaDutRobWrite HumaDutRobMask HumaDutWritePath HumaDutChecker
 HumaDutFetchLine HumaDutRobFlags HumaDutResultPath.
From Huma Require Import HumaDutSlotsBank0 HumaDutCapture0.
From Huma Require Import HumaDutNoWrite HumaDutResult HumaDutResultCommon HumaDutResultGraph
  HumaDutLdStep HumaDutWbBase HumaDutPrf.
Import NoWrite.
From Huma Require Import HumaDutRdDecode.
Import RdDecode.
From Huma Require Import HumaDutRdPlan.
Import RdPlan.
Module RdLookup.
Lemma chunk {A} (xs:list A) n m a : In a (firstn n (skipn m xs)) -> In a xs.
Proof.
  intro I. rewrite <- (firstn_skipn m xs). apply in_or_app. right.
  rewrite <- (firstn_skipn n (skipn m xs)). apply in_or_app. now left.
Qed.
Lemma subset : incl (map RdPlan.key rows) entries.
Proof.
  change (incl (firstn 6 (skipn 1 entries) ++ firstn 8 (skipn 12 entries) ++ firstn 28 (skipn 23 entries)) entries).
  intros a I. rewrite !in_app_iff in I. destruct I as [I|[I|I]];exact (chunk entries _ _ a I).
Qed.
Lemma concat st pre rest :
  ResultPath.run st (pre ++ rest) = prepend st pre (ResultPath.run st rest).
Proof.
  induction pre as [|s ss IH];[reflexivity|]. cbn [app ResultPath.run prepend]. now rewrite IH.
Qed.
Fixpoint lookup st x xs :=
  match xs with
  | [] => None
  | r::tl =>
    let next := lookup st x tl in
    if matches_word x (RdPlan.key r) then gates st (extra r) (Some (payload r)) next else next
  end.
Definition source st x := lookup st x rows.
Lemma route d st (H:observed d st) ss xs :
  linked st ss xs -> incl (map RdPlan.key xs) entries ->
  nth 0 (ResultPath.run st ss) None = lookup st (word st 209152) xs.
Proof.
  revert ss. induction xs as [|r tl IH];intros ss L I;[exact L|].
  destruct L as [A B].
  pose proof (IH _ B (fun a J => I _ (or_intror J))) as Y.
  pose proof (RdDecode.compare d st H (RdPlan.key r)
    (proj1 (Forall_forall _ _) NoWrite.certificate _ (I _ (or_introl eq_refl)))) as X.
  rewrite <- (firstn_skipn (size r) ss),concat,A. unfold RdPlan.select. rewrite X,Y. reflexivity.
Qed.
Lemma front st tail :
  PhysicalGuard.active st -> LoadDecode.accepted st = true ->
  nth 0 (prepend st (firstn 3 program) tail) None = nth 0 tail None.
Proof.
  intros [[_ A] _] F.
  assert (B:flag st 104581=true) by
    (unfold flag,word;change (sfind 104581 st = NativeStore.value 1 1) in A;rewrite A;reflexivity).
  unfold LoadDecode.accepted in F. apply andb_true_iff in F as [I D]. apply negb_true_iff in I.
  cbv beta iota zeta delta [program firstn prepend ResultPath.step_at Graph.cmd Result.id nth].
  rewrite I,B,D. reflexivity.
Qed.
Lemma chosen d st (H:observed d st) :
  PhysicalGuard.active st -> LoadDecode.accepted st = true ->
  ResultPath.chosen st = source st (word st 209152).
Proof.
  intros A F. unfold ResultPath.chosen.
  rewrite <- (firstn_skipn 3 program),concat,front by assumption.
  exact (route d st H _ _ (wiring st) subset).
Qed.
Lemma enabled d st (H:observed d st) v xs :
  incl (map RdPlan.key xs) entries ->
  lookup st (word st 209152) xs = Some v ->
  existsb (flag st) (map pin entries) = true.
Proof.
  induction xs as [|r tl IH];intros J E;[discriminate E|].
  cbn [lookup] in E. destruct (matches_word _ _) eqn:T.
  - pose proof (J _ (or_introl eq_refl)) as P.
    apply existsb_exists. exists (pin (RdPlan.key r)). split;[now apply in_map|].
    rewrite (RdDecode.compare d st H _ (proj1 (Forall_forall _ _) NoWrite.certificate _ P)). exact T.
  - exact (IH (fun a K => J _ (or_intror K)) E).
Qed.
End RdLookup.
