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
From Huma Require Import HumaDutPriority HumaDutEdge HumaDutEdgeRetire.

From Huma Require Import HumaDutCsrEvent HumaDutLoadCore.

Import LoadLogic.
From Huma Require Import HumaDutLoadFetch HumaDutLoadDecode HumaDutLoadHistory HumaDutReadRoute.
From Huma Require Import HumaDutFetchLine.

From Huma Require Import HumaDutGprOrigin HumaDutGprCommit HumaDutNoWrite HumaDutGprAddr
 HumaDutRetire.

From Huma Require Import HumaDutSequential HumaDutLdEnable HumaDutNoWrite.
From Huma Require Import HumaDutGprPositiveLookup HumaDutGprOriginMatch HumaDutResultRd.
From Huma Require Import HumaDutPipelineWidth HumaDutStqFastTypeQNoA HumaDutRdStep.
From Huma Require Import HumaDutGprPositive HumaDutGprPositiveOp HumaDutGprPositivePins
 HumaDutResultRd HumaDutRdLookup HumaDutStqFastTypeRetire.
From Huma Require Import HumaDutPipelineLoadPorts HumaDutPipelineLoadReport HumaDutGprAddr
 HumaDutStqFastTypeStore HumaDutPipelineFlow HumaDutGprCommit HumaDutRdPlan
 HumaDutPipelineStoreMasks HumaDutIrqWinner.
From Huma Require Import HumaDutLoadDecode HumaDutRdDecode HumaDutLoadCore HumaDutOrdinaryEntry HumaDutReadRoute.
Module PipelineLoadAddress.
Definition gate (op:Z) r:=match NoWrite.kind (RdPlan.key r),RdPlan.extra r with
 | NoWrite.Code,[(k,false)] => (k=?7237) && (NoWrite.lit (RdPlan.key r)=?op)
 | _,_=>false end.
Lemma lookup st xs: flag st 7237=false ->
 existsb (gate (LoadHistory.key (word st 209152))) xs=true ->
 RdLookup.lookup st (word st 209152) xs<>None.
Proof.
 intro G. induction xs as [|r xs IH];[discriminate|]. cbn [existsb RdLookup.lookup].
 rewrite orb_true_iff. intros [A|B].
 - unfold gate in A. unfold RdDecode.matches_word.
   destruct (NoWrite.kind (RdPlan.key r));try discriminate.
   destruct (RdPlan.extra r) as [|[k b] tail];try discriminate.
   destruct b;try discriminate. destruct tail;try discriminate.
   apply andb_true_iff in A as [Z Y]. apply Z.eqb_eq in Z. subst k.

   rewrite <- LoadHistory.canonical in Y.
   change (LoadLogic.decode st) with (RdDecode.pattern (word st 209152) NoWrite.Code) in Y.
   rewrite Y. cbn [RdPlan.gates]. rewrite G. discriminate.
 - destruct (RdDecode.matches_word _ _);[apply GprPositiveLookup.gates|];exact (IH B).
Qed.
Lemma selected st x:x=word st 209152 -> flag st 7237=false ->
 LoadHistory.loads (LoadHistory.key x)=true -> RdLookup.source st x<>None.
Proof.
 intros -> G K. refine (lookup st RdPlan.rows G _).
 unfold LoadHistory.loads in K. rewrite !orb_true_iff,!Z.eqb_eq in K.
 destruct K as [<-|[<-|[<-|[<-| <-]]]];vm_compute;reflexivity.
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

Hypothesis S0:PipelineLoadReport.safe env s j.
Lemma address : GprCommit.destination old i=bitSlice x 7 12 /\
 GprAddr.rd st (FetchLine.instruction old i)=bitSlice x 7 12.
Proof.
 destruct S0 as (Y&A&D).
 pose proof (PipelineLoadPorts.clear _ _ _ _ L E N F I K Y A D) as O.
 destruct (PipelineFlow.entry _ _ _ _ L E O) as [T C].
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as J. fold i in J.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (StqFastTypeRetire.clean _ _ _ _ i L J E T) as B.
 unfold LdEnable.trap in T. apply orb_false_iff in T as [U V]. split.
 - pose proof (StqFastTypeStore.load_opcode _ K) as Op.
   unfold x,old,i in *. destruct j as [|j0].
   { destruct E as [_ [R _]]. destruct P as (m & ins & outs & rows & _ & _ & _ & _ & _ & F0 & _).
     discriminate (Retire.unique _ _ _ _ _ R F0). }
   unfold old,x in *. rewrite (GprPositive.destination _ _ _ _ _ P J),B,U;[reflexivity|].
   unfold GprPositiveOp.writer,GprPositivePins.codes. cbn [In]. right;right;right;right;left;symmetry;exact Op.
 - destruct (Frame.at_edge _ _ _ _ L) as [d H].
   pose proof (proj2 (EdgeRetire.active_iff _ _ _ _ L) E) as Act.
   pose proof (RdStep.accepted d st old H Act C U V) as Acc.
   assert (R:ResultRd.trapped st=false).
   { fold old st in O. unfold ResultRd.trapped,flag. rewrite (proj2 (proj2 O)).
     pose proof (proj2 (OrdinaryEntry.quiet _ _ _ _ L E F I)) as Q. fold st in Q. rewrite Q. reflexivity. }
   assert (X:FetchLine.instruction old i=x).
   { unfold old. rewrite (Sequential.instruction _ _ _ _ i P J).
     exact (eq_sym (proj2 (PipelineWidth.instruction _ _ _ _ L N E))). }
   unfold GprAddr.rd. rewrite X,R,Acc.
   assert (Instr:x=word st 209152).
   { pose proof (LoadFetch.fetch _ _ _ _ L Act) as W. fold st i in W. rewrite Acc in W.
     unfold st,i in W. rewrite (PipelineStoreMasks.raw _ _ _ _ L E N) in W. exact (eq_sym W). }
   assert (Gate:flag st 7237=false).
   { destruct (LoadDecode.decode_logic d st H Act) as (_&_&Q&_).
     rewrite (ReadRoute.bit_value _ _ _ _ Q).
     pose proof (proj1 (PipelineLoadPorts.enabled _ _ _ _ L E N F I K Y A D)) as Z.
     fold st in Z. unfold LoadDecode.enabled in Z. apply andb_true_iff in Z as [_ Z].
     apply negb_true_iff in Z. unfold LoadDecode.failed. rewrite Z,andb_false_r. reflexivity. }
   pose proof (selected st x Instr Gate K) as Z. destruct (RdLookup.source st x);congruence.
Qed.
Theorem registers n:(67<=n<=68)%nat -> PhysicalEvent.passes st n.
Proof.
 intro B. refine (GprAddr.on_trace _ _ _ _ L n B _). intro.
 destruct address as [X Z]. apply GprPositive.needs. exact (eq_trans X (eq_sym Z)).
Qed.
End Report.
End PipelineLoadAddress.
