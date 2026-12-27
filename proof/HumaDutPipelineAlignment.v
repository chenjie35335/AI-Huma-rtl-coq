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
From Huma Require Import HumaDutRobFlags HumaDutPc.
From Huma Require Import HumaDutTrapLogic.
From Huma Require Import HumaDutTrapPriority HumaDutTrapCases HumaDutTrapRoute
  HumaDutRobWrite HumaDutRetire HumaDutInput.
From Huma Require Import HumaDutTrapAgreement HumaDutSeqFault HumaDutCsrEvent HumaDutNpcEvent HumaDutEdge HumaDutPriority HumaDutCsr HumaDutCsrPrecise HumaDutCsrAlias HumaDutCsrExact.
Module PipelineAlignment.
Definition head st :=
 (RobFlags.kind st 0=1 \/ RobFlags.kind st 0=2 \/ RobFlags.kind st 0=4) /\
 TrapPriority.pages st=0 /\ RobFlags.on st 0 12=false /\ CsrIrq.taken st=false.
Theorem quiet d st : observed d st -> head st ->
 flag st 89897=false /\ flag st 57100=false.
Proof.
 intros H [K [P [I Q]]].
 pose proof (ReadRoute.bit_value _ _ _ _ (TrapAgreement.exception d st H)) as R.
 pose proof (TrapAgreement.agreement d st H) as C.
 unfold TrapAgreement.mismatch,TrapCases.conflict in C.
 unfold TrapCases.rob in R.
 rewrite P,I,Q in R. rewrite P,I,Q in C.
 destruct K as [K|[K|K]]; rewrite K in R,C;
 destruct (flag st 89879),(flag st 89897),(flag st 57100);simpl in R,C;try discriminate;auto.
Qed.
Definition alignment_gap old st := head old /\ word st 215646<>0.
Theorem gap d old e st : observed d old -> observed e st ->
 alignment_gap old st ->
 flag old 89897=false /\ flag old 57100=false /\ word st 99521<>0.
Proof.
 intros H J [K A]. destruct (quiet d old H K) as [R C].
 refine (conj R (conj C _)). intro F. exact (A (SeqFault.no_align_fault e st J F)).
Qed.
Definition excluded env (s:nat->IFF) j :=
 Slots.slot (env (S j))=0%nat /\
 Priority.event (env j) (env (S j)) (fst(s j)) 0 /\
 alignment_gap (fst(s j)) (fst(s(S j))).
Theorem incompatible init env s j :
 DutTrace.legal init env s (S j) -> excluded env s j ->
 ~PhysicalEvent.sources (fst(s(S j))).
Proof.
 intros L [_ [_ A]] X.
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 destruct (Frame.at_edge _ _ _ _ L) as [e J].
 destruct (gap _ _ _ _ H J A) as [R [_ T]].
 pose proof (NpcEvent.trap_source _ _ J X (or_intror T)) as C.
 rewrite (NpcEvent.captured _ _ _ _ L) in C.
 unfold flag in R. rewrite C in R. discriminate.
Qed.
Lemma port d st : observed d st -> PhysicalGuard.active st ->
 word st 99521<>0 -> flag st 232765=false -> ~PhysicalEvent.passes st 25.
Proof.
 intros H A T R.
 assert (F:Bank.Frame d st) by (destruct H;constructor;assumption).
 destruct (Bank.defined F 134%nat 46%nat 208710 4 ltac:(vm_compute;auto)) as [c [C _]].
 destruct (PhysicalGuard.at_bit d st (Frame.lookup d st H) 99521 831 429 ltac:(vm_compute;auto)) as [sync S].
 destruct sync.
 2:{ exfalso. apply T. unfold word. rewrite (proj2 (PhysicalGuard.field _ _ _ _ S)). reflexivity. }
 pose proof (proj1 (PhysicalEvent.irq F c true C (PhysicalGuard.field _ _ _ _ S) A)) as X.
 rewrite orb_true_r in X.
 destruct (PhysicalGuard.at_bit d st (Frame.lookup d st H) 232765 846 799 ltac:(vm_compute;auto)) as [v V].
 rewrite (ReadRoute.bit_value _ _ _ _ V) in R. subst v.
 pose proof (pairs_exact 25%nat ltac:(lia)) as [N [M O]].
 pose proof (CsrPrecise.comparator d st H 832 477 103231 232765 100663 0 1 1 M V X
   ltac:(lia) ltac:(lia)) as B.
 pose proof (CsrAlias.driven H 115%nat 28%nat 334309 50%nat 362396
   ltac:(vm_compute;auto) ltac:(vm_compute;reflexivity)) as G.
 pose proof (CsrAlias.driven H 832%nat 477%nat 103231 51%nat 362397 ltac:(vm_compute;auto) O) as D.
 assert (En:DutTrace.signal st 362396 1 1).
 { destruct (CsrExact.report _ _ H A) as [U W]. split;[exact U|now rewrite G]. }
 unfold PhysicalEvent.passes. rewrite (nth_error_nth _ _ [] N),Forall_cons_iff.
 intros [L _]. destruct (L En) as [_ Z]. cbn [snd] in Z. rewrite D,B in Z. discriminate.
Qed.
Theorem fails25 init env s j :
 DutTrace.legal init env s (S j) -> excluded env s j ->
 ~PhysicalEvent.passes (fst(s(S j))) 25.
Proof.
 intros L [I [E A]].
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 destruct (Frame.at_edge _ _ _ _ L) as [e J].
 destruct (gap _ _ _ _ H J A) as [R [_ T]].
 apply (port _ _ J);[apply (proj2 (EdgeRetire.active_iff _ _ _ _ L));rewrite I;exact E|exact T|].
 unfold flag. rewrite (NpcEvent.captured _ _ _ _ L). exact R.
Qed.
End PipelineAlignment.
