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
From Huma Require Import HumaDutFaultVector HumaDutFaultFetch HumaDutFaultMemory
 HumaDutFaultSystem HumaDutFaultBranch HumaDutFaultEcall HumaDutSequential HumaDutFetchLine
 HumaDutLoadDecode HumaDutLoadFetch.
From Huma Require Import HumaDutFaultPage HumaDutFaultData HumaDutStqProtocol
 HumaDutLoadHistory HumaDutRefinement HumaDutFetchValid.
Module FaultStore.
Definition safe old st i :=
 FetchValid.fault old i=false /\ FaultData.aligned st /\ FaultData.permitted st=true.
Theorem clear start env s j :
 DutTrace.legal start env s (S j) ->
 let old:=fst (s j) in let st:=fst (s (S j)) in let i:=Slots.slot (env (S j)) in
 Priority.event (env j) (env (S j)) old i ->
 Refinement.translation env s j i -> word st 208728=0 ->
 StqProtocol.stores (LoadHistory.key (Sequential.fetch env s j i))=true ->
 (word st 99521=0 <-> safe old st i).
Proof.
 intros L old st i E W I K.
 pose proof (FaultPage.accepted _ _ _ _ L E W) as X. fold old st i in X.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (proj2 (EdgeRetire.active_iff _ _ _ _ L) E) as A.
 assert (D:FetchValid.fault old i=false -> (word st 99521=0 <-> FaultData.aligned st /\ FaultData.permitted st=true)).
 { intro F. rewrite F in X.
   destruct (FaultFetch.clear d st H A I X) as (B & P & Q).
 pose proof (LoadFetch.fetch _ _ _ _ L A) as R. fold st i in R. rewrite B in R.
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as J.
 unfold st,i in R. rewrite (FetchLine.previous _ _ _ _ _ L J),(Sequential.instruction _ _ _ _ _ (DutEdge.previous _ _ _ _ L) J) in R.
 fold st i in R. rewrite <- R in K.
   apply (FaultData.vector _ _ H A B). right.
   unfold LoadDecode.store,hit. rewrite LoadHistory.canonical. exact K. }
 split.
 - intro N.
   rewrite (NpcFetch.page_checked d st H A I N) in X. symmetry in X.
   pose proof (proj1 (negb_true_iff _) X) as F.
   exact (conj F (proj1 (D F) N)).
 - intros [F M]. exact (proj2 (D F) M).
Qed.
End FaultStore.
