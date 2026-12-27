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
From Huma Require Import HumaDutArbWriter HumaDutArbIssue.
Module ArbHistory.
(* The write at S k uses the execution outputs and kill logic at k.
   The reset at the committing edge can override this pending value. *)
Definition event (snapshots:nat -> IFF) a k :=
  match k with
  | O => Some 0
  | S j => if flag (fst (snapshots k)) PhysicalGuard.running
           then ArbIssue.issue (fst (snapshots j)) a else Some 0
  end.
Definition last (snapshots:nat -> IFF) a j y :=
  exists k, (k<=j)%nat /\ event snapshots a k = Some y /\
    forall n, (k<n<=j)%nat -> event snapshots a n = None.
Definition produces (snapshots:nat->IFF) j i y :=
  let a := Prf.preg (fst (snapshots j)) i in
  if a =? 0 then 0 = y else last snapshots a j y.
Lemma observed_event start env snapshots j a :
  DutTrace.legal start env snapshots j -> a<>0 ->
  write (fst (snapshots j)) a = event snapshots a j.
Proof.
  intros L A. destruct j as [|j];[|exact (ArbIssue.on_trace _ _ _ _ a L A)].
  destruct (DutInput.at_edge _ _ _ _ L) as [d [H [P _]]].
  destruct L as (m & ins & outs & rows & M & I & O1 & R & S & [_ T] & _).
  pose proof (proj2 (Retire.reset_path _ _ false H (eq_trans (P _ _ _ Retire.reset_row) T))) as F.
  unfold write,flag,word. rewrite F. reflexivity.
Qed.
Lemma newest_cons (f:State->option Z) x xs y :
  ArbWriter.newest f (x::xs) y <->
  (f x = Some y \/ f x = None /\ ArbWriter.newest f xs y).
Proof.
  split.
  - intros ([|h t] & v & os & E & Q & W).
    + injection E as -> _. now left.
    + injection E as -> E. inversion Q;subst. right. split;[assumption|].
      exists t,v,os. auto.
  - intros [W|[Q (t & v & os & E & P & W)]].
    + exists [],x,xs. auto.
    + exists (x::t),v,os. rewrite E. split;[reflexivity|]. split;[constructor;assumption|exact W].
Qed.
Lemma last_succ snapshots a j y :
  last snapshots a (S j) y <->
  (event snapshots a (S j) = Some y \/ event snapshots a (S j) = None /\ last snapshots a j y).
Proof.
  split.
  - intros (k & K & W & Q). destruct (Nat.eq_dec k (S j)) as [->|N];[now left|].
    right. split;[apply Q;lia|]. exists k. split;[lia|]. split;[assumption|]. intros n T. apply Q;lia.
  - intros [W|[T (k & K & W & Q)]].
    + exists (S j). split;[lia|]. split;[assumption|intros;lia].
    + exists k. split;[lia|]. split;[assumption|].
      intros n N. destruct (Nat.eq_dec n (S j));[subst;assumption|apply Q;lia].
Qed.
Lemma trace start env snapshots j a y :
  DutTrace.legal start env snapshots j -> a<>0 ->
  (last snapshots a j y <->
    ArbWriter.newest (fun st => write st a) (PrfHistory.history snapshots (S j)) y).
Proof.
  intros L A. induction j as [|j IH];cbn [PrfHistory.history].
  - rewrite newest_cons,(observed_event _ _ _ _ _ L A). split.
    + intros (k & K & W & Q). assert (k=O) by lia. subst k. now left.
    + intros [W|[F _]];[exists O;split;[lia|split;[exact W|intros;lia]]|discriminate F].
  - fold (PrfHistory.history snapshots (S j)). rewrite last_succ,newest_cons,(observed_event _ _ _ _ _ L A),
      (IH (DutEdge.previous _ _ _ _ L)). reflexivity.
Qed.
Theorem equivalent start env snapshots j i y :
  DutTrace.legal start env snapshots (S j) ->
  (produces snapshots j i y <-> ArbWriter.produces snapshots j i y).
Proof.
  intro L. unfold produces,ArbWriter.produces.
  destruct (Prf.preg _ _ =? 0) eqn:T;[reflexivity|].
  apply Z.eqb_neq in T. exact (trace _ _ _ _ _ _ (DutEdge.previous _ _ _ _ L) T).
Qed.
End ArbHistory.
