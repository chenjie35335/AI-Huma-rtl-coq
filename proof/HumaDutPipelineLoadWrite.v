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
From Huma Require Import HumaDutFrame HumaDutBus HumaDutSlots HumaDutSlotsBank0 HumaDutCapture
 HumaDutCapture0.
Import Frame Bus Capture.
From Huma Require Import HumaDutPriority HumaDutEdge HumaDutEdgeRetire.

From Huma Require Import HumaDutCsrEvent HumaDutLoadCore.

Import LoadLogic.
From Huma Require Import HumaDutLoadFetch HumaDutLoadDecode HumaDutLoadHistory HumaDutReadRoute.
From Huma Require Import HumaDutFetchLine.

From Huma Require Import HumaDutGprOrigin HumaDutGprCommit HumaDutNoWrite HumaDutGprData.

From Huma Require Import HumaDutSequential HumaDutNoWrite.
From Huma Require Import HumaDutGprOriginMatch HumaDutUValue HumaDutExLoadReplay.
From Huma Require Import HumaDutPipelineWidth HumaDutStqFastTypeQNoA.
From Huma Require Import HumaDutRdLookup HumaDutExLoadReplay HumaDutUValue.
From Huma Require Import HumaDutPipelineLoadPorts HumaDutPipelineLoadReport HumaDutStqFastTypeStore
 HumaDutGprData HumaDutGprCommit HumaDutRdPlan HumaDutPipelineStoreMasks HumaDutIrqWinner.
From Huma Require Import HumaDutLoadDecode HumaDutRdDecode HumaDutLoadCore HumaDutReadRoute.
From Huma Require Import HumaDutPipelineLoadAddress HumaDutPipelineLoadPayload
 HumaDutUpper HumaDutResultPath.
Module PipelineLoadWrite.
Definition row_ok r:=if NoWrite.lit (RdPlan.key r) mod 128 =? 3 then
 match NoWrite.kind (RdPlan.key r),RdPlan.extra r with
 | NoWrite.Code,[(k,false)]=> k=?7237 | _,_=>false end else true.
Lemma verified : forallb row_ok RdPlan.rows=true.
Proof. vm_compute;reflexivity. Qed.
Definition choose op xs := find (fun r=>NoWrite.lit (RdPlan.key r)=?op) xs.
Lemma pick_load st xs:let x:=word st 209152 in let op:=LoadHistory.key x in
 forallb row_ok xs=true -> op mod 128=3 -> x mod 128=3 -> flag st 7237=false ->
 RdLookup.lookup st x xs=option_map RdPlan.payload (choose op xs).
Proof.
 intros x op. induction xs as [|r xs IH];[reflexivity|].
 intros R O X G. apply andb_true_iff in R as [B U].
 unfold choose. cbn [RdLookup.lookup find]. unfold row_ok in B.
 destruct (NoWrite.lit (RdPlan.key r) mod 128 =? 3) eqn:K.
 - unfold RdDecode.matches_word. destruct (NoWrite.kind (RdPlan.key r));try discriminate.
   destruct (RdPlan.extra r) as [|[k b] t];try discriminate.
   destruct b;try discriminate. destruct t;try discriminate. apply Z.eqb_eq in B. subst k.
   assert (W: RdDecode.pattern x NoWrite.Code mod 2^32=op) by exact (LoadHistory.canonical st).
   rewrite W. destruct (NoWrite.lit _ =? op);[cbn [RdPlan.gates];rewrite G;reflexivity|exact (IH U O X G)].
 - apply Z.eqb_neq in K.
   destruct (RdDecode.matches_word x (RdPlan.key r)) eqn:M.
   { exfalso. apply K. rewrite (Upper.opcode _ _ M). exact X. }
   destruct (NoWrite.lit (RdPlan.key r)=?op) eqn:D;[apply Z.eqb_eq in D;rewrite D in K;contradiction|].
   exact (IH U O X G).
Qed.
Definition data st op:=option_map (fun r=>ResultPath.payload st (RdPlan.payload r))
   (choose op RdPlan.rows).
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
Lemma result : UValue.write st x (Capture.prior old i pc pc_in)=data st (LoadHistory.key x).
Proof.
 destruct S0 as (Y&A&D).
 pose proof (proj2 (EdgeRetire.active_iff _ _ _ _ L) E) as Act.
 pose proof (proj1 (PipelineLoadPorts.enabled _ _ _ _ L E N F I K Y A D)) as Z.
 fold st in Z. unfold LoadDecode.enabled in Z. apply andb_true_iff in Z as [Acc Z].
 apply andb_true_iff in Acc as [Acc _]. apply negb_true_iff in Z.
 assert (Instr:x=word st 209152).
 { pose proof (LoadFetch.fetch _ _ _ _ L Act) as W. fold st i in W. rewrite Acc in W.
   unfold st,i in W. rewrite (PipelineStoreMasks.raw _ _ _ _ L E N) in W. exact (eq_sym W). }
 assert (Gate:flag st 7237=false).
 { destruct (Frame.at_edge _ _ _ _ L) as [d H].
   destruct (LoadDecode.decode_logic d st H Act) as (_&_&Q&_).
   rewrite (ReadRoute.bit_value _ _ _ _ Q).
   unfold LoadDecode.failed. rewrite Z,andb_false_r. reflexivity. }
 assert (O:LoadHistory.key x mod 128=3).
 { unfold LoadHistory.loads in K. rewrite !orb_true_iff,!Z.eqb_eq in K.
   destruct K as [<-|[<-|[<-|[<-| <-]]]];reflexivity. }
 pose proof (StqFastTypeStore.load_opcode _ K) as X.
 unfold UValue.write. rewrite X. cbn [orb Z.eqb].
 unfold RdLookup.source. rewrite Instr in O,X |- *.
 rewrite (pick_load st RdPlan.rows verified O X Gate). unfold data.
 destruct (choose _ _);reflexivity.
Qed.
Definition value:=bitSlice x 7 12<>0 ->
 data st (LoadHistory.key x)=Some (ExLoadReplay.read s j i).
Theorem commit : GprCommit.contract s j i <-> value.
Proof.
 destruct (PipelineLoadAddress.address _ _ _ _ L E N F I K S0) as [B R]. fold old st i x in B,R.
 unfold GprCommit.contract. cbv zeta. fold old st. rewrite R,B.
 assert (X:FetchLine.instruction old i=x).
 { unfold old. rewrite (Sequential.instruction _ _ _ _ i (DutEdge.previous _ _ _ _ L) (proj1 (Slots.on_trace _ _ _ _ L))).
   exact (eq_sym (proj2 (PipelineWidth.instruction _ _ _ _ L N E))). }
 rewrite X,result. unfold value. tauto.
Qed.
Theorem registers n:(67<=n<=70)%nat -> ((69<=n)%nat -> value) -> PhysicalEvent.passes st n.
Proof.
 intros B Q. destruct (le_dec n 68).
 - exact (PipelineLoadAddress.registers _ _ _ _ L E N F I K S0 n ltac:(lia)).
 - refine (GprData.writeback _ _ _ _ L _ n ltac:(lia)).
   apply (proj1 (GprCommit.equivalent _ _ _ _ L (proj2 (EdgeRetire.active_iff _ _ _ _ L) E))).
   exact (proj2 commit (Q ltac:(lia))).
Qed.
Theorem zero n:bitSlice x 7 12=0 -> (67<=n<=70)%nat -> PhysicalEvent.passes st n.
Proof. intros Z B. exact (registers n B (fun _ NZ=>False_rect _ (NZ Z))). Qed.
End Report.
Section Combined.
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

Theorem priority :
 (PipelineLoadReport.safe env s j -> PipelineLoadPayload.origin env s j) ->
 (PipelineLoadReport.safe env s j -> value env s j) ->
 ((forall n,(17<=n<=25 \/ 62<=n<=70)%nat -> PhysicalEvent.passes st n) <->
 PipelineLoadReport.safe env s j).
Proof.
 intros A B. pose proof (PipelineLoadPayload.priority _ _ _ _ L E N F I K A) as P.
 split;[intro T;apply P;intros n R;apply T;lia|].
 intros V n R. destruct (le_dec n 66) as [U|U];[exact (proj2 P V n ltac:(lia))|].
 exact (registers _ _ _ _ L E N F I K V n ltac:(lia) (fun _=>B V)).
Qed.
End Combined.
End PipelineLoadWrite.
