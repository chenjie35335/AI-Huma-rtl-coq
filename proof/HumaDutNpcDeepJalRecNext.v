From Coq Require Import Bool Lia ZArith.
From Huma Require Import HumaDutTrace HumaDutFrame HumaDutEdge HumaDutFrontRetired HumaDutPriority
 HumaDutSlots HumaDutNpcDeepJalRecOperands HumaDutNpcDeepRecord HumaDutNpcDeepStable HumaDutMatchFtqRead
 HumaDutNpcDeepRob HumaDutNpcDeepJointNext HumaDutNpcDeepQueue HumaDutStqFastTypeQNoA
 HumaDutSharedIssue HumaDutNpc HumaDutCsrIrq HumaDutBus HumaDutLoadCore HumaDutNpcDeepJointIsolation HumaDutRobDonePhysical
 HumaDutRobDoneExecute HumaDutRobDoneIssueData HumaDutRobDoneProgress.
Import Frame Bus LoadLogic.
Local Open Scope Z_scope.
From Huma Require Import HumaDutEdge.
Module NpcDeepJalRecNext.
Definition aligned env s j old st i :=
 StqFastTypeQNoA.rv32im s j /\
 NpcDeepJointIsolation.partial s j (RobPhysical.index old i) /\
 NpcDeepRob.valid (Npc.ty old i) (NpcDeepQueue.decoded env s j i) /\
 forall k l, NpcDeepRecord.source s j old i (S k) l ->
   flag (fst (s k)) (RobExecute.issued l)=true ->
   RobIssueData.source (fst(s k)) l=RobProgress.address old (Z.of_nat i) ->
   NpcDeepJalRecOperands.route env s j i k l st.
Definition paths env s j old st i :=
 SharedIssue.paths env s j old st i \/
 ((CsrIrq.taken old || CsrIrq.synchronous old)=false /\ word old 89879=0 /\
  Npc.ctl old i=true /\ aligned env s j old st i).
Theorem reduce init env s j :
 DutTrace.legal init env s (S j) ->
 let i:=Slots.slot (env (S j)) in let old:=fst(s j) in let st:=fst(s(S j)) in
 Priority.event (env j) (env (S j)) old i ->
 paths env s j old st i -> SharedIssue.paths env s j old st i.
Proof.
 intros L i old st E [R|(X&F&C&N&I&V&B)];[exact R|].
 pose proof (DutEdge.previous _ _ _ _ L) as J.
 pose proof (FrontRetired.history _ _ _ _ J N) as H.
 pose proof (FrontRetired.recovered _ _ _ _ i J H) as W.
 unfold SharedIssue.paths. rewrite X,F,C. cbn iota.
 left. split;[exact (or_introl H)|]. split;[exact I|]. split;[exact V|].
 intros k l D P Q.
 exact (NpcDeepJalRecOperands.linked _ _ _ _ _ _ L E C (or_intror H) W D (B k l D P Q)).
Qed.
End NpcDeepJalRecNext.
