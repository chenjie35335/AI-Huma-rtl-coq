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
From Huma Require Import HumaDutCapture HumaDutPtwNextDrobCheck.
Module PtwDrobStep.
Import PtwDrobCheck Select.
Fixpoint accepted st xs := match xs with []=>None | s::ss=>
 if flag st (id (enable s)) then Some (id (data s)) else accepted st ss end.
Definition winner st k xs:=match accepted st xs with Some p=>p|None=>id k end.
Section Gates.
Variables d st : State.
Hypotheses (H:observed d st) (U:routed d st).
Local Notation B := (PhysicalGuard.read d st).
Lemma inactive k p0 n q f t p j w v :
  row_at cells p0 n = Some (assignment k w (VExprCond (node q) (node f) (node t))) ->
  0<w -> input_at f p j -> B q false -> good d st w (node t) v -> good d st w (node k) v.
Proof.
  intros Row W I Q [X T]. destruct (U _ _ _ I) as [u R].
  split;[exact X|]. apply (compute _ _ H _ _ _ _ _ _ Row).
  apply Pack.resize_same; [exact W|exact X|].
  unfold ev,node in T|-*. cbn [evalExpr].
  unfold PhysicalGuard.read in Q. unfold rd in R.
  change (rd d st t = value w v) in T. unfold rd in T. rewrite R,Q,T. reflexivity.
Qed.
Lemma priority k r xs : B (id r) false -> checks cell ext k r xs=true ->
 good d st 130 (op (head k xs)) (word st (winner st k xs)).
Proof.
 intros R. induction xs as [|s ss IH];cbn [checks].
 - intros K. exact (PhysicalPc.get _ _ H _ _ _ _ (size_ok _ _ K)).
 - rewrite !andb_true_iff. intros [[[[[G P] I] A] M] X].
   pose proof (tap_bit _ _ H _ _ _ (size_ok _ _ G)) as T.
   pose proof (PhysicalPc.get _ _ H _ _ _ _ (size_ok _ _ P)) as Y.
   pose proof (LoadLogic.mux _ _ H _ _ _ _ _ _ _ _ _ _ (line_ok _ _ _ _ _ A)
    ltac:(lia) T Y (IH X)) as F.
   pose proof (inactive _ _ _ _ _ _ _ _ _ _ (line_ok _ _ _ _ _ M)
    ltac:(lia) (input_ok _ I) R F) as V.
   unfold winner in *. cbn [accepted]. destruct (flag st (id (enable s)));exact V.
Qed.
Lemma register e : check cell ext e=true -> flag st (id (erase e))=false ->
 word st (id (din e)) = word st (winner st (regq e) (chain e)).
Proof.
 unfold check. rewrite !andb_true_iff. intros [[[G A] M] X] N.
 pose proof (tap_bit _ _ H _ _ _ (size_ok _ _ G)) as R. rewrite N in R.
 pose proof (priority _ _ _ R X) as Y.
 pose proof (LoadLogic.mux _ _ H _ _ _ _ _ _ _ false 0 _ (line_ok _ _ _ _ _ M)
    ltac:(lia) R ltac:(split;[lia|reflexivity]) Y) as V.
 exact (MatchFtqBus.same _ _ _ _ _ V).
Qed.
End Gates.
Definition pin l:=Tap (id l) 130 None (ReadZero.page l) (idx l).
Theorem edge start env snapshots j e : DutTrace.legal start env snapshots (S j) ->
 check cell ext e=true -> let st:=fst (snapshots j) in flag st (id (erase e))=false ->
 word (fst (snapshots (S j))) (id (regq e)) = word st (winner st (regq e) (chain e)).
Proof.
 intros L C st N. destruct (ExLoadMux.frame _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H U]].
 fold st in H,U. rewrite <- (register _ _ H U _ C N). destruct (DutEdge.at_edge _ _ _ _ L) as [a [B J]].
 assert (F : Capture.ff 130 (pin (regq e)) (pin (din e))).
 { unfold check in C. rewrite !andb_true_iff in C. destruct C as [[[G A] M] X].
   split;[reflexivity|]. split;[lia|]. split;[|exact (line_ok _ _ _ _ _ A)].
   split;[exact (width_of _ _ _ (line_ok _ _ _ _ _ M))|reflexivity]. }
 exact (Capture.capture _ _ _ B J _ _ _ F).
Qed.
End PtwDrobStep.
