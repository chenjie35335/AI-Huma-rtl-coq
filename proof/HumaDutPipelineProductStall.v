From Coq Require Import List ZArith Bool Lia.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From Huma Require Import HumaDutFrame HumaDutBus HumaDutPriority HumaDutEdge HumaDutGprOrigin
 HumaDutLdEnable HumaDutStqFastTypeQNoA HumaDutFrontRetired HumaDutRobDonePhysical.
From coqutil.Z Require Import BitOps.
Import Frame Bus.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
From Huma Require Import HumaDutWbRob HumaDutWbRobRetained HumaDutWbRobNonzero HumaDutWbRobPacket
 HumaDutWbRobCommit HumaDutLoadCore HumaDutReadZero.
From Huma Require Import HumaDutStqFastTypeQBHeldRelay HumaDutReadZero HumaDutPipelineDelivery
 HumaDutRobDonePort.
From Huma Require Import HumaDutGprOriginMatch.
From Huma Require Import HumaDutWbRobOwned HumaDutGprOrigin HumaDutStqWrite HumaDutBus
 HumaDutLdEnable.
From Huma Require Import HumaDutNpcDeepLdIqTicket HumaDutStqFastTypeQBHeldCover HumaDutArbExec.

From Huma Require Import HumaDutPipelineRecovery.

From Huma Require Import HumaDutPipelineProductTrace HumaDutPipelineProductGrant
 HumaDutPipelineProductRead HumaDutPipelineProductClass HumaDutPipelineProductDrive
 HumaDutStqFastTypeQBHeldBefore HumaDutNpcDeepLifeWait HumaDutStqFastTypeQBFwdM
 HumaDutStqFastTypeQBHeldLong HumaDutStqFastTypeQBHeldSlow HumaDutNpcDeepLdIqLong HumaDutExMulLookup
 HumaDutMatchExtract.
From Huma Require HumaMul.
From Huma Require Import HumaDutPipelineDivideDrive HumaDutPipelineDivideClass HumaDutExDiv
 HumaDutStqFastTypeQBHeldSelectAlu.
From Huma Require Import HumaDutGprIqGrant HumaDutGprIqLayout HumaDutNpcDeepLdIqFeed.
Module PipelineProductStall.
Import WbRob WbRobRetained WbRobNonzero LoadLogic ReadZero.
Definition prior s p n u q:= StqFastTypeQBHeldLong.start s p n u q /\
 StqFastTypeQBHeldSlow.slow (fst(s p)) u /\ NpcDeepLdIqLong.chrono s p u q.
Lemma code x c : ExMulLookup.encoding x c -> PipelineProductTrace.code_of x=14.
Proof.
 intros [_ [E _]].
 pose proof (MatchExtract.nested x 12 3 2 1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as H.
 change (StqWrite.cut (bitSlice x 12 15) 2 1=bitSlice x 14 15) in H.
 unfold PipelineProductTrace.code_of,PipelineProductTrace.mode. rewrite <-H,E. destruct c;reflexivity.
Qed.
Inductive engine:=Multiply (c:HumaMul.Op)|Divide.
Definition matches x mode:=match mode with
 | Multiply c=>ExMulLookup.encoding x c | Divide=>PipelineDivideClass.encoding x end.
Definition expected x mode a b:=match mode with
 | Multiply c=>HumaMul.expected c a b
 | Divide=>ExDiv.DC.expected (PipelineDivideDrive.model (bitSlice x 12 15) a b) end.
Definition ports mode (u:nat):=match mode with
 | Multiply _=>u=O \/ u=2%nat | Divide=>u=1%nat \/ u=3%nat end.
Lemma arithmetic x mode : matches x mode -> PipelineProductTrace.arithmetic x.
Proof. destruct mode;[intros [O [_ T]]|intros [O [T _]]];exact (conj O T). Qed.
Lemma mask d st u : observed d st -> flag st 89879=false -> flag st 236994=true ->
 StqFastTypeQBHeldSlow.slow st u ->
 Z.land (pick st 32 (slot (StqFastTypeQBHeldSelectAlu.win u) 113)) (word st 165934)=0.
Proof.
 intros H Clear Repair Slow. destruct u as [|[|[|[|u]]]];try contradiction.
 - exact (StqFastTypeQBFwdM.mul0 _ _ H Clear Repair Slow).
 - exact (StqFastTypeQBFwdM.div0 _ _ H Clear Repair Slow).
 - exact (StqFastTypeQBFwdM.mul2 _ _ H Clear Repair Slow).
 - exact (StqFastTypeQBFwdM.div1 _ _ H Clear Repair Slow).
Qed.
Lemma route_value init env s k i t m p mode target :
 DutTrace.legal init env s (S k) ->
 Priority.event (env k) (env (S k)) (fst(s k)) i ->
 StqFastTypeQNoA.rv32im s k ->
 LdEnable.trap (fst(s k))=false ->
 let x:=GprOriginMatch.insn (GprOrigin.source s k i) in
 matches x mode -> bitSlice x 7 12<>0 ->
 let n:=RobPhysical.index (fst(s k)) i in
 allocated_lane s k n t m -> (S(S t)<=p<k)%nat ->
 (forall u,(u<6)%nat -> enabled (fst(s p)) (StqFastTypeQBHeldSelectAlu.win u)=true ->
   rob_idx (fst(s p)) (StqFastTypeQBHeldSelectAlu.win u)=Z.of_nat n ->
   forall q,prior s p n u q -> GprIqGrant.route s t m q (GprIqLayout.arg u) ->
   expected x mode (NpcDeepLdIqFeed.src1 (fst(s q)) u) (NpcDeepLdIqFeed.src2 (fst(s q)) u)=target) ->
 forall w l r,In (w,(l,r)) mapping -> enabled (fst(s p)) w=true -> rob_idx (fst(s p)) w=Z.of_nat n ->
 WbRobPacket.allowed (fst(s p)) w=true /\ WbRobPacket.writes (fst(s p)) w=true /\
 regtag (fst(s p)) w=WbRobOwned.rename s t m /\
 word (fst(s p)) (id (ArbExec.result r))=target.
Proof.
 intros L E R T x O NZ n A P D w l r M X Z.
 pose proof (DutEdge.previous _ _ _ _ L) as K.
 pose proof (StqFastTypeQNoA.plain _ _ _ _ K R) as B.
 destruct (PipelineRecovery.ticket _ _ _ _ K B) as [Launch Guard].
 pose proof (StqFastTypeQBHeldCover.maintained NpcDeepLdIqTicket.circuit init env s k K B
  (FrontRetired.pending _ _ _ _ K B) Launch Guard) as History.
 destruct (StqFastTypeQBHeldRelay.lookup _ _ _ M) as (u&U&->&Route).
 assert (N:(n<128)%nat) by (destruct (RobPhysical.event _ _ _ _ _ L E) as (I&V&_);exact(proj1(RobPort.coordinates _ _ V I))).
 destruct (History p n u ltac:(lia) N U X Z) as (q&CT&[(Q&F&Tag&Run) _]&_&_&Em).
 destruct (PipelineProductGrant.dispatched init env s k i t m p q u L E A T (arithmetic _ _ O) NZ ltac:(lia) ltac:(lia) Em) as (Birth&Grant&Ty&Fn&W&Den&Dest).
 pose proof (D u U X Z) as Values.
 pose proof (prefix _ _ _ _ p K ltac:(lia)) as Pp.
 pose proof (prefix _ _ _ _ q K ltac:(lia)) as Qq.
 destruct (Frame.at_edge _ _ _ _ Pp) as [d H].
 pose proof (proj1 (proj2 (PipelineDelivery.resident _ _ _ _ _ _ _ L E R A))) as Win.
 destruct (Win p ltac:(lia)) as (Power&Clear&_).

 destruct (Frame.at_edge _ _ _ _ Qq) as [e J].
 fold x in Ty,Fn.
 assert (Trace:ports mode u /\ StqFastTypeQBHeldSlow.slow (fst(s p)) u /\ NpcDeepLdIqLong.chrono s p u q).
 { destruct mode as [c|].
   - rewrite (code _ c O) in Ty. exact (PipelineProductClass.mul _ _ _ _ _ _ J U Ty CT).
   - rewrite (PipelineDivideClass.code _ O) in Ty. exact (PipelineDivideClass.divide _ _ _ _ _ _ J U Ty CT). }
 destruct Trace as (Ports&Slow&Chrono).
 pose proof (Values q (conj (conj Q (conj F (conj Tag Run))) (conj Slow Chrono)) Grant) as Eq.
 split.
 { unfold WbRobPacket.allowed. rewrite (WbRobCommit.running _ _ _ _ Pp Power),Clear.
   destruct (flag (fst(s p)) 236994) eqn:Repair;[|reflexivity].
   rewrite (mask _ _ _ H Clear Repair Slow). reflexivity. }
 pose proof (f_equal (fun v:option (WbRob.winner * WbRob.lane) =>
    match v with Some (_,(_,route)) => id (ArbExec.result route) | _ => 0 end) Route) as Key.
 rewrite <-Eq. destruct mode as [c|];cbn [expected].
 - rewrite (code _ c O) in Ty. rewrite (proj1 (proj2 O)) in Fn.
   pose proof (proj2 (proj2 Chrono)) as Time.
   assert (Power2:forall v,(q<=v<p)%nat -> DutTrace.signal (env v) reset_n_id 1 1).
   { intros v G. pose proof (prefix _ _ _ _ v K ltac:(lia)) as V.
     exact (NpcDeepLifeWait.power _ _ _ _ V (StqFastTypeQBHeldBefore.power _ _ _ _ V (Run v G))). }
  destruct Ports as [->| ->]; change (p=S(S q)) in Time; subst p.
   + destruct (PipelineProductDrive.trace0 _ _ _ _ c Pp (Power2 q ltac:(lia)) (Power2 (S q) ltac:(lia)) F Ty Fn W Den Slow) as (Write&Res&Reg).
     split;[apply Z.eqb_eq;exact Write|]. split;[exact (eq_trans Reg Dest)|].
     change (53437=id (ArbExec.result r)) in Key. rewrite <-Key. exact Res.
   + destruct (PipelineProductDrive.trace2 _ _ _ _ c Pp (Power2 q ltac:(lia)) (Power2 (S q) ltac:(lia)) F Ty Fn W Den Slow) as (Write&Res&Reg).
     split;[apply Z.eqb_eq;exact Write|]. split;[exact (eq_trans Reg Dest)|].
     change (53444=id (ArbExec.result r)) in Key. rewrite <-Key. exact Res.
 - destruct Ports as [->| ->].
   + destruct (PipelineDivideDrive.trace0 _ _ _ _ _ _ _ (prefix _ _ _ _ (S p) K ltac:(lia)) Q Run (proj1 (proj2 Chrono)) Slow Fn Den Dest) as (Write&Reg&Res).
     split;[apply Z.eqb_eq;exact Write|]. split;[exact Reg|].
     change (53440=id (ArbExec.result r)) in Key. rewrite <-Key. exact Res.
   + destruct (PipelineDivideDrive.trace1 _ _ _ _ _ _ _ (prefix _ _ _ _ (S p) K ltac:(lia)) Q Run (proj1 (proj2 Chrono)) Slow Fn Den Dest) as (Write&Reg&Res).
     split;[apply Z.eqb_eq;exact Write|]. split;[exact Reg|].
     change (53447=id (ArbExec.result r)) in Key. rewrite <-Key. exact Res.
Qed.
Lemma route init env s k i t m p mode :
 DutTrace.legal init env s (S k) ->
 Priority.event (env k) (env (S k)) (fst(s k)) i ->
 StqFastTypeQNoA.rv32im s k ->
 LdEnable.trap (fst(s k))=false ->
 let x:=GprOriginMatch.insn (GprOrigin.source s k i) in
 matches x mode -> bitSlice x 7 12<>0 ->
 let n:=RobPhysical.index (fst(s k)) i in
 allocated_lane s k n t m -> (S(S t)<=p<k)%nat ->
 PipelineProductRead.operands prior s k p n t m ->
 forall w l r,In (w,(l,r)) mapping -> enabled (fst(s p)) w=true -> rob_idx (fst(s p)) w=Z.of_nat n ->
 WbRobPacket.allowed (fst(s p)) w=true /\ WbRobPacket.writes (fst(s p)) w=true /\
 regtag (fst(s p)) w=WbRobOwned.rename s t m /\
 word (fst(s p)) (id (ArbExec.result r))=expected x mode (word (fst(s(S k))) 215200) (word (fst(s(S k))) 215215).
Proof.
 intros L E R T x O NZ n A P D.
 refine (route_value _ _ _ _ _ _ _ _ mode _ L E R T O NZ A P _).
 intros u U En Y q Q G. destruct (D u U En Y q Q G) as [X1 Y1].
 now rewrite X1,Y1.
Qed.
Lemma produced init env s k i t m p c :
 DutTrace.legal init env s (S k) ->
 Priority.event (env k) (env (S k)) (fst(s k)) i ->
 StqFastTypeQNoA.rv32im s k ->
 LdEnable.trap (fst(s k))=false ->
 let x:=GprOriginMatch.insn (GprOrigin.source s k i) in
 ExMulLookup.encoding x c -> bitSlice x 7 12<>0 ->
 let n:=RobPhysical.index (fst(s k)) i in
 allocated_lane s k n t m -> (S(S t)<=p<k)%nat ->
 PipelineProductRead.operands prior s k p n t m ->
 forall w l r,In (w,(l,r)) mapping -> enabled (fst(s p)) w=true -> rob_idx (fst(s p)) w=Z.of_nat n ->
 WbRobPacket.allowed (fst(s p)) w=true /\ WbRobPacket.writes (fst(s p)) w=true /\
 regtag (fst(s p)) w=WbRobOwned.rename s t m /\
 word (fst(s p)) (id (ArbExec.result r))=HumaMul.expected c (word (fst(s(S k))) 215200) (word (fst(s(S k))) 215215).
Proof. exact (route init env s k i t m p (Multiply c)). Qed.
End PipelineProductStall.
