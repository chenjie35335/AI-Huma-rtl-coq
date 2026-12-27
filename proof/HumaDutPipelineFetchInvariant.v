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
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutStq HumaDutRobFlags
  HumaDutReclaim HumaDutReadRoute.
From Huma Require Import HumaDutPtwNext HumaDutEdge HumaDutEdgeRetire HumaDutReadZero
  HumaDutPc HumaDutRetire.
From Huma Require HumaWalkChecker.
Import ReadZero LoadLogic PtwNext.
From Huma Require Import HumaDutPtwNextEdge.
Import PtwEdge.
From Huma Require Import HumaDutPtwNextLevel HumaDutPtwNextReg.
From Huma Require Import HumaDutPtwNextVpn.
From Huma Require Import HumaDutPtwNextAddress.
Import PtwAddress.
From Huma Require Import HumaDutPtwNextHit.
Import PtwHit.
From Huma Require Import HumaDutPtwNextState.
Import PtwState.
From Huma Require Import HumaDutPtwNextFsm HumaDutPtwNextRoute.
Import PtwFsm PtwRoute PtwVpn.
From Huma Require Import HumaDutPtwNextPacket.
Import PtwPacket.
From Huma Require Import HumaDutPtwNextClient.
Import PtwClient.
From Huma Require Import HumaDutPtwNextSave HumaDutReadTree.
Import PtwSave.
From Huma Require Import HumaDutPtwNextPublish HumaDutPtwNextHistory HumaDutPtwNextPair.
Import PtwPublish PtwHistory PtwPair.
From Huma Require Import HumaDutPtwNextResponse.
Import PtwResponse.
From Huma Require Import HumaDutPtwNextControl.
Import PtwControl.
From Huma Require Import HumaDutPtwNextFlush.
Import PtwFlush.
From Huma Require Import HumaDutPtwNextInflight HumaDutPtwNextValid.
From Huma Require Import HumaDutPipelineFetchPending HumaDutPipelineFetchPicked.
From Huma Require Import HumaDutPipelineFetchOccupancy.
Import PipelineFetchOccupancy.
From Huma Require Import HumaDutPipelineFetchTransition HumaDutPipelineFetchVpnEdge HumaDutStqWrite.
Import PipelineFetchVpnEdge StqWrite.
Module PipelineFetchInvariant.
Definition active st:=flag st 262126=true /\ flag st 262129=true.
Definition sent st:=cut (payload st) 59 1=1 /\ cut (payload st) 58 1=1.
Definition coherent st:=unique st /\ (busy st=true -> active st /\ word st 262132=word st 271567).
Lemma power init env s j: DutTrace.legal init env s j ->
 flag (env j) reset_n_id=true -> DutTrace.signal (env j) reset_n_id 1 1.
Proof.
 intros L E. destruct (DutInput.at_edge _ _ _ _ L) as [d [H [X Y]]].
 destruct (Y _ _ _ Retire.reset_row) as [v [B V]].
 change (sfind 2 (env j)=value 1 v) in V. unfold flag,word,reset_n_id in E. rewrite V in E.
 change ((v=?1)=true) in E. apply Z.eqb_eq in E. subst v. split;[lia|exact V].
Qed.
Section Circuit.
Variables (init:State) (env:nat->State) (s:nat->IFF).
Hypothesis issue:forall d st, observed d st -> routed d st -> flag st 160117=false ->
 (flag st 329871=true -> sent st) /\ (active st -> flag st 329871=false).
Hypothesis hold:forall d st, observed d st -> routed d st -> flag st 160117=false ->
 (flag st 160116=true -> flag st 271565=true) /\
 (active st -> flag st 160116=false -> sent st /\ cut (payload st) 38 20=word st 262132).
Lemma invariant j: DutTrace.legal init env s (S j) -> coherent (fst(s(S j))).
Proof.
 induction j as [|j IH];intro L.
 - destruct (PipelineFetchTransition.equations _ _ _ _ L) as (P&F&R).
   destruct L as (m & ins & outs & rows & M & I & O & E & _ & [_ Reset] & _).
   assert (Z0:flag (env 0%nat) reset_n_id=false) by (unfold flag,word;rewrite Reset;reflexivity).
   unfold coherent,unique,busy. rewrite P,F,R,Z0. split;[reflexivity|discriminate].
 - pose proof (DutEdge.previous _ _ _ _ L) as Prev. destruct (IH Prev) as [I B].
   destruct (Stq.on_trace _ _ _ _ Prev) as [d [H U]].
   set (st:=fst(s(S j))) in *. set (a:=fst(s(S(S j)))).
   destruct (PipelineFetchTransition.step _ _ _ _ L I (fun C=>proj1 (hold _ _ H U C))
     (fun C Q=>proj2 (issue _ _ H U C) (proj1 (B Q)))) as [X Y].
   split;[exact X|]. intro K. destruct (Y K) as (En&C&D). fold st in D.
   destruct (edge _ _ _ _ L (power _ _ _ _ Prev En) C) as (V&P&F&R). fold st a in V,P,F,R.
   assert (T:sent st /\ cut (payload st) 38 20=word a 271567).
   { rewrite R. destruct D as [Take|[Old Free]].
     - rewrite Take. split;[|reflexivity]. apply (proj1 (issue _ _ H U C)).
       rewrite (proj1 (wires _ _ H)),andb_true_iff in Take. exact (proj1 Take).
     - destruct (B Old) as [A Eq]. destruct (proj2 (hold _ _ H U C) A Free) as [Sent Q].
       split;[exact Sent|]. destruct (flag st 177429);[reflexivity|exact (eq_trans Q Eq)]. }
   destruct T as [[A S0] W]. unfold active,flag. fold a. rewrite V,P,F,A,S0,W. repeat split.
Qed.
End Circuit.
End PipelineFetchInvariant.
