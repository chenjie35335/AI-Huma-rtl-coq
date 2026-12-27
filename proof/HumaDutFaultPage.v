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
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus HumaDutSlots
  HumaDutSlotsBank0 HumaDutPack HumaDutSelect HumaDutCapture HumaDutCapture0
  HumaDutPc HumaDutDest.
Import Frame NativeStore Bus Capture PhysicalPc.
From Huma Require Import HumaDutNpc HumaDutPriority HumaDutEdge HumaDutEdgeRetire.
Import Npc.
From Huma Require Import HumaDutCsrEvent HumaDutLoadCore.
Import LoadLogic.
From Huma Require Import HumaDutNpcFault.
From Huma Require Import HumaDutReadRoute HumaDutLdStep HumaDutNoWrite HumaDutRdLookup
 HumaDutGprPositiveLookup HumaDutArithmetic HumaDutLdClass HumaDutNpcFetch.
From Huma Require Import HumaDutFaultArithmetic HumaDutFetchValid HumaDutWalkNextGate
 HumaDutWalkNextMode HumaDutSequential HumaDutRefinement.
Module FaultPage.
Lemma accepted start env s j :
 DutTrace.legal start env s (S j) ->
 let old:=fst (s j) in let st:=fst (s (S j)) in let i:=Slots.slot (env (S j)) in
 Priority.event (env j) (env (S j)) old i ->
 Refinement.translation env s j i -> NpcFetch.fetched st = negb (FetchValid.fault old i).
Proof.
 intros L old st i E W.
 destruct (Refinement.translation_records _ _ _ _ L E W) as (_ & _ & _ & _ & V & _).
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 unfold NpcFetch.fetched,NpcFetch.vm,NpcFetch.valid_page.
 rewrite (ReadRoute.bit_value _ _ _ _ (proj1 (WalkGate.satp_bits d st H))).
 exact (eq_sym V).
Qed.
Theorem arithmetic start env s j :
 DutTrace.legal start env s (S j) ->
 let old:=fst (s j) in let st:=fst (s (S j)) in let i:=Slots.slot (env (S j)) in
 Priority.event (env j) (env (S j)) old i ->
 Refinement.translation env s j i -> word st 208728=0 ->
 GprPositiveLookup.encoding (Sequential.fetch env s j i) ->
 (word st 99521=0 <-> FetchValid.fault old i=false).
Proof.
 intros L old st i E W I K.
 pose proof (accepted _ _ _ _ L E W) as X. fold st old i in X.
 split.
 - intro N. destruct (Frame.at_edge _ _ _ _ L) as [d H].
   rewrite (NpcFetch.page_checked d st H (proj2 (EdgeRetire.active_iff _ _ _ _ L) E) I N) in X.
   symmetry in X. exact (proj1 (negb_true_iff _) X).
 - intro F. refine (FaultArithmetic.clear _ _ _ _ L E I _ K).
   rewrite F in X. exact X.
Qed.
End FaultPage.
