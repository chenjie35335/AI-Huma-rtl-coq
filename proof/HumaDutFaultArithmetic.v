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
Module FaultArithmetic.
Theorem clear start env s j :
 DutTrace.legal start env s (S j) ->
 let st:=fst (s (S j)) in let i:=Slots.slot (env (S j)) in
 Priority.event (env j) (env (S j)) (fst (s j)) i ->
 word st 208728=0 -> NpcFetch.fetched st=true ->
 GprPositiveLookup.encoding (Sequential.fetch env s j i) -> word st 99521=0.
Proof.
 intros L st i E I V K.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (proj2 (EdgeRetire.active_iff _ _ _ _ L) E) as A.
 destruct (FaultFetch.clear d st H A I V) as (B & P & Q).
 pose proof (LoadFetch.fetch _ _ _ _ L A) as R. fold st i in R. rewrite B in R.
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as J.
 unfold st,i in R. rewrite (FetchLine.previous _ _ _ _ _ L J),(Sequential.instruction _ _ _ _ _ (DutEdge.previous _ _ _ _ L) J) in R.
 fold st i in R. rewrite <- R in K.
 destruct (FaultMemory.clear _ _ H K) as (M & N & X & Y).
 destruct (FaultEcall.clear _ _ H K) as (U & S0 & T & D).
 exact (FaultVector.clear _ _ H M N P U S0 T X Y D (FaultSystem.clear _ _ H K)
   Q (FaultBranch.clear _ _ H K)).
Qed.
End FaultArithmetic.
