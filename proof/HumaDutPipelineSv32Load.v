From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus HumaDutSlots.
Import Frame Bus.
From Huma Require Import HumaDutPriority HumaDutEdgeRetire.

From Huma Require Import HumaDutCsrEvent HumaDutLoadCore.
Import LoadLogic.

From Huma Require Import HumaDutReadRoute HumaDutLdClass.
From Huma Require Import HumaDutFaultFetch HumaDutLoadDecode HumaDutLoadFetch.
From Huma Require Import HumaDutFaultData HumaDutLoadHistory.
From Huma Require Import HumaDutPtwNextInputs HumaDutWalkNext HumaDutPtwNextRefResult
 HumaDutWalkNextGate HumaDutIrqWinner HumaDutOrdinaryEntry HumaDutPipelineStoreFault
 HumaDutGprOrigin HumaDutGprOriginMatch HumaDutStqFastTypeQNoA.
From Huma Require Import HumaDutPtwNextAccess.
From Huma Require Import HumaDutPtwDataPermit HumaDutPipelineFetchReport HumaDutPipelineStoreMasks
 HumaDutLdFault HumaDutStqStaMode HumaDutWalkNextGate HumaDutPtwNextInputs HumaDutWalkNext.
From Huma Require Import HumaDutPtwDataChild HumaDutPipelineDataReport HumaDutPtwNextRefResult.
Module PipelineSv32Load.
Definition permit old i :=
 if StqStaMode.direct old then true else
 PtwDataPermit.pair (bitSlice (WalkNext.data old i) 65 97) (bitSlice (WalkNext.data old i) 0 32)
    (StqStaMode.effective old StqStaMode.mstatus StqStaMode.privilege) (word old 235490) false.
Theorem translated old i m :
 StqStaMode.direct old=false ->
 StqStaMode.effective old StqStaMode.mstatus StqStaMode.privilege=PtwAccess.PA.mode_code m ->
 let r:=bitSlice (WalkNext.data old i) 65 97 in let y:=bitSlice (WalkNext.data old i) 0 32 in
 (permit old i=true <-> PtwDataPermit.valid r y m (word old 235490) false=true /\
                        PtwRefResult.supported r y=true).
Proof.
 intros D M r y. unfold permit. rewrite D,M,PtwDataPermit.classified. apply andb_true_iff.
Qed.

Section Report.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis F:word old 89879=0.
Hypothesis I:IrqWinner.admits old.
Hypothesis K:LoadHistory.loads (LoadHistory.key x)=true.
Lemma load25 : PhysicalEvent.passes st 25 <->
 PipelineFetchReport.accepts old i=true /\ FaultData.aligned st /\ permit old i=true.
Proof.
 pose proof (PipelineStoreFault.ordinary _ _ _ _ L E F I) as R. fold st in R. rewrite R.
 pose proof (PipelineFetchReport.required _ _ _ _ L E F I) as Req.
 enough (G:PipelineFetchReport.accepts old i=true ->
          (word st 99521=0 <-> FaultData.aligned st /\ permit old i=true)).
 { split;[intro Z;exact (conj (Req Z) (proj1 (G (Req Z)) Z))|intros [V D];exact (proj2 (G V) D)]. }
 intro V. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (proj2 (EdgeRetire.active_iff _ _ _ _ L) E) as Act.
 unfold old,i in V. rewrite <- (PipelineFetchReport.selected _ _ _ _ L) in V.
 destruct (FaultFetch.clear d st H Act (proj2 (OrdinaryEntry.quiet _ _ _ _ L E F I)) V) as [B _].
 assert (S0:LoadDecode.load st=true).
 { unfold LoadDecode.load,hit. rewrite LoadHistory.canonical.
   pose proof (LoadFetch.fetch _ _ _ _ L Act) as Y. fold st i in Y. rewrite B in Y.
   rewrite Y. unfold st,i. rewrite (PipelineStoreMasks.raw _ _ _ _ L E N). exact K. }
 assert (M:LdClass.memory st) by (left;exact S0).
 assert (Non:LoadDecode.store st=false).
 { destruct (LoadDecode.store st) eqn:J;[rewrite (LoadDecode.exclusive _ J) in S0;discriminate|reflexivity]. }
 rewrite (FaultData.vector d st H Act B M).
 enough (W:FaultData.aligned st -> FaultData.permitted st=permit old i).
 { split;intros [A U];split;[exact A|rewrite <- W;assumption|exact A|rewrite W;assumption]. }
 intro A.
 pose proof (proj2 (FaultData.alignment _ _ H Act B M) A) as Z.
 destruct (LdFault.data d st H M Act B) as (_ & _ & _ & _ & OK).
 change (flag st 213849=false) in Z. rewrite OK,negb_false_iff in Z.
 pose proof (StqStaMode.synced _ _ _ _ L) as T. change (flag st 99402=flag st 212721 && negb (StqStaMode.direct old)) in T.
 rewrite (ReadRoute.bit_value _ _ _ _ (proj2 (WalkGate.satp_bits d st H))),Z in T.
 pose proof (PtwInputs.selected _ _ _ _ false L) as X.
 change (word st 104268=bitSlice (WalkNext.data old i) 65 97) in X.
 rewrite (PtwDataPermit.circuit d st H Act).
 unfold PtwDataPermit.allowed,LoadDecode.writing,permit.
 pose proof (PipelineDataReport.mode _ _ _ _ L) as Mode. fold st old in Mode.
 pose proof (PtwDataChild.selected _ _ _ _ L) as Child.
 change (word st 104328=bitSlice (WalkNext.data old i) 0 32) in Child.
 rewrite B,Non,T,X,(proj1 Mode),(proj2 Mode),Child. destruct (StqStaMode.direct old);reflexivity.
Qed.
End Report.
End PipelineSv32Load.
