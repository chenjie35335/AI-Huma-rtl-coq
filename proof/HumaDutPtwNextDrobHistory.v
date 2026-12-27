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
From Huma Require Import HumaDutExLoadMux.
Import ExLoadMux.
From Huma Require Import HumaDutStqPack HumaDutExLoadRob HumaDutLdTrace.
From Huma Require Import HumaDutPtwNextLineArray HumaDutWalkNext HumaDutMatchFtqLogic.
From Huma Require Import HumaDutPtwNextDrob HumaDutPtwNextDrobRead HumaDutPtwNextDrobCheck
  HumaDutPtwNextDrobMatrix HumaDutPtwNextDrobStep.
Module PtwDrobHistory.
Import PtwDrobCheck PtwDrobMatrix PtwDrobStep.
Definition slot q:= nth (Z.to_nat q) table (Entry (L 0 0 0) (L 0 0 0) (L 0 0 0) []).
Lemma proved q : 0<=q<128 -> check cell ext (slot q)=true.
Proof.
 intros Q. apply (proj1 (Forall_forall _ _) verified). apply nth_In.
 change (Z.to_nat q<128)%nat. lia.
Qed.
Lemma index q : 0<=q<128 -> id (regq (slot q))=PtwDrobRead.bank q.
Proof.
 intro Q.
 assert (T:forallb (fun i=>id (regq (slot (Z.of_nat i))) =? PtwDrobRead.bank (Z.of_nat i))
   (seq 0 128)=true) by (vm_compute;reflexivity).
 apply forallb_forall with (x:=Z.to_nat q) in T;[|apply in_seq;lia].
 rewrite Z2Nat.id in T by lia. now apply Z.eqb_eq.
Qed.
Local Opaque slot.
Definition live st q:=flag st (id (erase (slot q)))=false.
Definition selected st q := accepted st (chain (slot q)).
Definition last_write (snaps:nat->State*State) j q t port :=
 (t<j)%nat /\ live (fst (snaps t)) q /\ selected (fst (snaps t)) q=Some port /\
 forall u,(t<u<j)%nat -> live (fst (snaps u)) q /\ selected (fst (snaps u)) q=None.
Lemma win st q p : selected st q=p ->
 word st (winner st (regq (slot q)) (chain (slot q))) =
 word st (match p with Some k=>k|None=>PtwDrobRead.bank q end) \/
 id (regq (slot q))<>PtwDrobRead.bank q.
Proof.
 intros <-. destruct (Z.eq_dec (id (regq (slot q))) (PtwDrobRead.bank q)) as [Y|Y];[left|now right].
 unfold selected,winner. now rewrite Y.
Qed.
Lemma held start env snaps j q t port :
 DutTrace.legal start env snaps j -> 0<=q<128 -> last_write snaps j q t port ->
 word (fst (snaps j)) (PtwDrobRead.bank q) = word (fst (snaps t)) port.
Proof.
 intros L Q. induction j as [|j IH];intros (T & V & W & K);[lia|].
 destruct (Nat.eq_dec j t) as [E|E].
 - subst j. rewrite <- (index _ Q), (edge _ _ _ _ _ L (proved _ Q) V).
   destruct (win _ _ _ W);[assumption|contradict H;apply index;exact Q].
 - destruct (K j ltac:(lia)) as [A B].
   rewrite <- (index _ Q), (edge _ _ _ _ _ L (proved _ Q) A).
   destruct (win _ _ _ B) as [D|D];[|contradict D;apply index;exact Q].
   refine (eq_trans D _).
   apply IH;[exact (DutEdge.previous _ _ _ _ L)|].
   split;[lia|]. split;[exact V|]. split;[exact W|]. intros u U. apply K. lia.
Qed.
Definition origin snaps j i t port :=
 let st := fst (snaps j) in PtwDrobRead.same st i=true /\
 last_write snaps j (PtwDrob.robno st i) t port.
Theorem delivered start env snaps j i t port :
 DutTrace.legal start env snaps j -> (i<8)%nat -> origin snaps j i t port ->
 WalkNext.data (fst (snaps j)) i = word (fst (snaps t)) port.
Proof.
 intros L I [S W]. rewrite (PtwDrobRead.delivered _ _ _ _ _ L I S).
 exact (held _ _ _ _ _ _ _ L (proj1 (PtwDrob.on_trace _ _ _ _ _ L I)) W).
Qed.
End PtwDrobHistory.
