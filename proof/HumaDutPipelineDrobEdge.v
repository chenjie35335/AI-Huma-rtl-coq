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
From Huma Require Import HumaDutPtwNextDrobHistory HumaDutPipelineDrobFlag.
From Huma Require Import HumaDutPipelineDrobCheck.
From Huma Require Import HumaDutPipelineDrobMatrix.
From Huma Require Import HumaDutCapture.
Module PipelineDrobEdge.
Import Select PtwDrobCheck PtwDrobStep PipelineDrobCheck PipelineDrobMatrix.
Definition chosen st k xs:=match accepted st xs with
 | Some z=>PipelineDrobFlag.read st z | None=>word st (id k) end.
Section Circuit.
Variables d st:State.
Hypotheses (H:observed d st) (U:routed d st).
Lemma source l z : id l=PipelineDrobFlag.pin z -> atwidth l (Bus.size (field z l)) ->
 good d st 1 (tap_expr 1 (field z l)) (PipelineDrobFlag.read st z).
Proof.
 intros E A. assert (P:proper 1 (field z l)).
 { split;[exact A|]. unfold field,PipelineDrobFlag.offset,t. destruct (340317<=?z);cbn;lia. }
 pose proof (good_tap _ _ H 1 _ ltac:(lia) P) as G.
 unfold PipelineDrobFlag.read. rewrite <-E. exact G.
Qed.
Lemma priority k r xs ys : PhysicalGuard.read d st (id r) false -> checks cell ext k r xs ys=true ->
 good d st 1 (op (head k xs)) (chosen st k ys).
Proof.
 intros R. revert ys. induction xs as [|s ss IH];intros [|u us];cbn [checks];try discriminate.
 - intros K. exact (PhysicalPc.get _ _ H _ _ _ _ (size_ok _ _ K)).
 - rewrite !andb_true_iff,!Z.eqb_eq. intros [[[[[[[E G] W] P] I] A] M] X].
   pose proof (tap_bit _ _ H _ _ _ (size_ok _ _ G)) as T.
   pose proof (source _ _ W (size_ok _ _ P)) as Y.
   pose proof (LoadLogic.mux _ _ H _ _ _ _ _ _ _ _ _ _ (line_ok _ _ _ _ _ A)
    ltac:(lia) T Y (IH _ X)) as F.
   pose proof (PtwDrobStep.inactive _ _ H U _ _ _ _ _ _ _ _ _ _ (line_ok _ _ _ _ _ M)
    ltac:(lia) (input_ok _ I) R F) as V.
   unfold chosen in *. cbn [accepted]. rewrite <-E. destruct (flag st (id (enable s)));exact V.
Qed.
Lemma register e u:check cell ext e u=true -> flag st (id (erase u))=false ->
 word st (id (din e)) = chosen st (regq e) (chain u).
Proof.
 unfold check. rewrite !andb_true_iff,Z.eqb_eq. intros [[[[E G] A] M] X] N.
 pose proof (tap_bit _ _ H _ _ _ (size_ok _ _ G)) as R. rewrite <-E in N. rewrite N in R.
 pose proof (priority _ _ _ _ R X) as Y.
 pose proof (LoadLogic.mux _ _ H _ _ _ _ _ _ _ false 0 _ (line_ok _ _ _ _ _ M)
    ltac:(lia) R ltac:(split;[lia|reflexivity]) Y) as V.
 exact (MatchFtqBus.same _ _ _ _ _ V).
Qed.
End Circuit.
Definition pin l:=Tap (id l) 1 None (ReadZero.page l) (idx l).
Theorem edge start env snapshots j e u : DutTrace.legal start env snapshots (S j) ->
 check cell ext e u=true -> let st:=fst (snapshots j) in flag st (id (erase u))=false ->
 word (fst (snapshots (S j))) (id (regq e)) = chosen st (regq e) (chain u).
Proof.
 intros L C st N. destruct (ExLoadMux.frame _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H U]].
 fold st in H,U. rewrite <- (register _ _ H U _ _ C N). destruct (DutEdge.at_edge _ _ _ _ L) as [a [B J]].
 assert (F : Capture.ff 1 (pin (regq e)) (pin (din e))).
 { unfold check in C. rewrite !andb_true_iff in C. destruct C as [[[_ A] M] X].
   split;[reflexivity|]. split;[lia|]. split;[|exact (line_ok _ _ _ _ _ A)].
   split;[exact (width_of _ _ _ (line_ok _ _ _ _ _ M))|reflexivity]. }
 exact (Capture.capture _ _ _ B J _ _ _ F).
Qed.
Local Opaque slot PtwDrobHistory.slot bank.
Lemma hit st k xs p : accepted st xs = Some p -> chosen st k xs = PipelineDrobFlag.read st p.
Proof. unfold chosen. intros A. now rewrite A. Qed.
Lemma stay st k xs : accepted st xs = None -> chosen st k xs = word st (id k).
Proof. unfold chosen. intros A. now rewrite A. Qed.
Lemma held start env snaps j q t port :
 DutTrace.legal start env snaps j -> 0<=q<128 -> PtwDrobHistory.last_write snaps j q t port ->
 word (fst (snaps j)) (bank q) = PipelineDrobFlag.read (fst (snaps t)) port.
Proof.
 intros L Q. destruct (verified _ Q) as [I C].
 induction j as [|j IH];intros (T & V & W & K);[lia|].
 destruct (Nat.eq_dec j t) as [E|E].
 - subst j. rewrite <-I,(edge _ _ _ _ _ _ L C V).
   exact (hit _ _ _ _ W).
 - destruct (K j ltac:(lia)) as [A B].
   rewrite <-I,(edge _ _ _ _ _ _ L C A).
   rewrite (stay _ _ _ B),I.
   apply IH;[exact (DutEdge.previous _ _ _ _ L)|].
   split;[lia|]. split;[exact V|]. split;[exact W|]. intros u U. apply K. lia.
Qed.
End PipelineDrobEdge.
