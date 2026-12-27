From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus HumaDutSlots HumaDutEdge.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutCsrPathGroupDone HumaDutCsrPathReadValue HumaDutCsrPathResult
 HumaDutCsrPathPacket HumaDutStatusBits HumaDutGprPacket HumaDutResultPath.
From Huma Require Import HumaDutCsrPathGprRoute HumaDutCsrPathRequest HumaDutCsrPathProgress
 HumaDutCsrPathCompletion HumaDutCsrPathSerialLive HumaDutCsrPathClassHistory HumaDutWbRobRetained
 HumaDutWbRobExclusive HumaDutWbRobGeneration HumaDutWbRobOwned HumaDutWbRobTransition HumaDutWbRob
 HumaDutWbRobNonzero HumaDutWbRobOrdinary HumaDutLdEnable HumaDutPriority HumaDutRobDonePhysical
 HumaDutPrf HumaDutGprOrigin HumaDutGprOriginMatch HumaDutGprOriginCommit HumaDutRobFlags
 HumaDutCsrIrq HumaDutGprAddr HumaDutUValue HumaDutRdLookup HumaDutRdPlan HumaDutLoadHistory
 HumaDutResultRd HumaDutLoadDecode HumaDutChecker HumaDutCsrNormalImmediate HumaDutStoreRetirement
 HumaDutLoadFetch HumaDutCsrPathField HumaDutCsrPathDenied.
From Huma Require Import HumaDutCsrPathMarkAddress.

From Huma Require Import HumaDutCsrPathReadFamily HumaDutCsrPathCommit.
From Huma Require Import HumaDutCsrPathAllow HumaDutCsrPathDstIssue HumaDutSqNextReplay
 HumaDutStqFastTypeLink.
From Huma Require Import HumaDutCsrPathFreeRetire.
From Huma Require Import HumaDutCsrPathSnapInvariant.
From Huma Require Import HumaDutCsrPathRefReach HumaDutCsrPathSnapRepair HumaDutStqFastTypeQPlain.
From Huma Require Import HumaDutCsrPathPendingControl HumaDutNpcDeepTagUnited HumaDutRobDoneHistory.
From Huma Require Import HumaDutFrontRetired.
From Huma Require Import HumaDutCsrPathIqLimitReach.
From Huma Require Import HumaDutCsrPathIqOncePool HumaDutCsrPathIqPtrFinish.
From Huma Require Import HumaDutCsrPathIqPairControl.
From Huma Require Import HumaDutCsrPathGpr HumaDutPipelineResult HumaDutPipelineProductReplay
 HumaDutPipelineSeipOwner HumaDutStqFastTypeQNoA HumaDutReadZero HumaDutArbExec HumaDutArbReplay.
From Huma Require Import HumaDutPipelineZicsrIssue HumaDutPipelineZicsrProducer HumaDutCsrPathAliasRead.
From Huma Require Import HumaDutGprLast HumaDutWbRobRetained HumaDutArbResults HumaDutReadZero HumaDutArbIssue
 HumaDutArbExec HumaDutArbInteger HumaDutWbRobExclusive HumaDutGprLastAlu HumaDutBus HumaDutArbReplay HumaDutCsrIrq
 HumaDutPipelineProductStall HumaDutPipelineProductRead HumaDutExMulLookup HumaDutExAluGpr.
From Huma Require Import HumaDutLoadCore HumaDutStore HumaDutCsrPathAliasWindow HumaDutMatchDecodeBus.
Module PipelineZicsrSample.
Import Bus CsrPathReadFamily CsrPathRequest WbRobRetained CsrPathGprRoute.
(* Last physical register producer strictly before retirement. Under the
   path hypotheses the fallback at time zero is unreachable. *)
Fixpoint cycle (s:nat->IFF) a k :=
 match k with
 | O=>O
 | S j=>match ArbResults.results (fst (s j)) a with []=>cycle s a j | _=>j end
 end.
Lemma found s a k j : GprLast.last s a k j -> cycle s a k=j.
Proof.
 induction k as [|k IH];intros [J [H R]];[lia|].
 cbn [cycle]. destruct (Nat.eq_dec j k) as [->|D].
 - destruct (ArbResults.results (fst (s k)) a);[contradiction|reflexivity].
 - rewrite (R k ltac:(lia)). apply IH. split;[lia|]. split;[exact H|intros h B;apply R;lia].
Qed.
Definition from_port (s:nat->IFF) k i f :=
 value_at (fst (s (cycle s (Prf.preg (fst(s k)) i) k))) f.
Definition sample (s:nat->IFF) k i f :=
 match f with
 | Changing CsrPathAliasRead.MIP | Changing CsrPathAliasRead.SIP => from_port s k i f
 | _ => value_at (fst(s k)) f
 end.
Lemma result_at start env s k i f :
 DutTrace.legal start env s (S k) ->
 Priority.event (env k) (env (S k)) (fst(s k)) i ->
 CsrIrq.taken (fst(s k))=false ->
 PipelineResult.data s k i (fun st z=>word st z=value_at st f) ->
 ArbReplay.read s k i = from_port s k i f.
Proof.
 intros L E R [NZ [D G]].
  destruct (GprLast.final _ _ _ _ _ L E R NZ D) as (t & m & p & j & A & P & C & J & T & X).
  unfold from_port. rewrite (found _ _ _ _ J),X. destruct (ExAluGpr.inputs _ _ _ _ (WbRobRetained.prefix _ _ _ _ j (DutEdge.previous _ _ _ _ L)
    ltac:(pose proof (proj1 J);lia))) as (d & H & I).
  apply GprLastAlu.merge;[exact (proj1 (proj2 J))|]. intros y Y.
  destruct (WbRobExclusive.from_lane _ _ ArbIssue.lanes ArbExec.routes y Y) as (l & r & M & V & ->).
  rewrite <- (ArbInteger.selected _ _ H r),<- (ArbExec.path _ _ _ _ H (GprLastAlu.linked _ _ _ _ ArbExec.routes_checked M)).
  exact (G _ _ _ _ A P C J T l r M V).
Qed.
Lemma packet init env s k i f :
 DutTrace.legal init env s (S k) -> let old:=fst(s k) in let x:=instruction s k old i in
 let n:=RobPhysical.index old i in
 Priority.event (env k) (env (S k)) old i -> LdEnable.trap old=false ->
 candidate x=true -> bitSlice x 20 32=CsrPathReadFamily.address f ->
 GprOrigin.destination (GprOrigin.source s k i) (RobFlags.exceptions old i) (CsrIrq.taken old)<>0 ->
 StqFastTypeQNoA.rv32im s k -> RobFlags.kind old i=7 ->
 PipelineResult.data s k i (fun st z=>word st z=value_at st f).
Proof.
 intros L old x n E N X Addr Writes R K. pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (PipelineSeipOwner.contract _ _ _ _ _ L E R K) as G.
 assert (NZ:Prf.preg old i<>0).
 { refine (CsrPathFreeRetire.nonzero _ _ _ _ _ L E Writes _ (CsrPathSnapAllow.clean _ _ _ _ _ P (or_intror (StqFastTypeQNoA.plain _ _ _ _ P R)))).
   intros t m B. exact (proj2 (proj2 (CsrPathClassHistory.decoded _ _ _ _ _ L E K) _ _ B)). }
 pose proof (CsrPathDstIssue.mark _ _ _ Writes) as Mark.
 pose proof (proj1 (proj1 (orb_false_iff _ _) N)) as IRQ.
 destruct (CsrPathGroupDone.system _ _ _ _ _ L E IRQ (proj1 G) X) as (t&m&O&_).
 pose proof (proj1 (CsrPathCompletion.seed _ _ _ _ _ _ _ P O)) as A.

 refine (PipelineResult.run init env s k i (fun st z=>word st z=value_at st f)
    L E R NZ (proj2 (CsrPathClassHistory.decoded _ _ _ _ _ L E K)) _).
 intros u b B. destruct (WbRobNonzero.unique _ _ _ _ _ _ _ _ _ P A B) as [<- <-].
 intros j J C w l r I D Q.
 destruct (proj2 G t m O j J C) as [_ Port].
 destruct (Port w l r I D Q) as (Map&ALU&MUL).
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ j P ltac:(lia))) as [d H].
 destruct (mapped _ _ _ _ _ H I Map) as [Z Val].
 unfold WbRob.enabled in D. rewrite Map in D.
 pose proof (CsrPathCompletion.port _ _ H D ALU MUL) as Live.
 destruct (PipelineZicsrIssue.read _ _ _ _ _ _ _ _ _ L E N X Addr O J Live Mark)
    as (Run&Noflush&En&Dest&Data).
 destruct (CsrPathAllow.packet _ _ H _ Z Run Noflush Live ALU MUL) as (Al&Wr&Tag).

 destruct (WbRobNonzero.allocated_tag _ _ _ _ _ L E NZ) as (u&p&_&Owner&Y&Same).
 destruct (Owner _ _ A) as [-> ->].
 pose proof (eq_trans Tag Dest) as TD.
 refine (conj Al (conj (eq_trans Wr En) (conj TD _))).
 assert (NN:StatusBits.field (word (fst(s j)) 53201) 146 7<>0)
   by (rewrite (CsrPathResult.tag _ _ H Live ALU MUL),Dest,<-Y;exact NZ).
 assert (V:ReadZero.id (ArbExec.result r)=53437).
 { assert (Table: forallb (fun p=> negb (ReadZero.id (WbRob.completion (fst p))=?57471) || (ReadZero.id (ArbExec.result (snd (snd p)))=?53437)) WbRob.mapping=true) by (vm_compute;reflexivity).
   pose proof (proj1 (forallb_forall _ _) Table _ I) as U. cbn [fst snd] in U. rewrite Map,Z.eqb_refl in U. exact (proj1 (Z.eqb_eq _ _) U). }
 rewrite V. exact (eq_trans (CsrPathResult.value_out _ _ H Live ALU MUL NN) Data).
Qed.
Lemma actual init env s k i f :
 DutTrace.legal init env s (S k) -> let old:=fst(s k) in let x:=instruction s k old i in
 let n:=RobPhysical.index old i in
 Priority.event (env k) (env (S k)) old i -> LdEnable.trap old=false ->
 candidate x=true -> bitSlice x 20 32=CsrPathReadFamily.address f ->
 GprOrigin.destination (GprOrigin.source s k i) (RobFlags.exceptions old i) (CsrIrq.taken old)<>0 ->
 StqFastTypeQNoA.rv32im s k -> RobFlags.kind old i=7 ->
 ArbReplay.read s k i=from_port s k i f.
Proof.
 intros L old x n E N X Addr Writes R K.
 exact (result_at _ _ _ _ _ _ L E (proj1 (proj1 (orb_false_iff _ _) N))
   (packet _ _ _ _ _ _ L E N X Addr Writes R K)).
Qed.
Lemma window init env s k i f :
 DutTrace.legal init env s (S k) -> let old:=fst(s k) in let x:=instruction s k old i in
 let n:=RobPhysical.index old i in
 Priority.event (env k) (env (S k)) old i -> LdEnable.trap old=false ->
 candidate x=true -> bitSlice x 20 32=CsrPathReadFamily.address f ->
 GprOrigin.destination (GprOrigin.source s k i) (RobFlags.exceptions old i) (CsrIrq.taken old)<>0 ->
 StqFastTypeQNoA.rv32im s k -> RobFlags.kind old i=7 ->
 let h:=cycle s (Prf.preg old i) k in
 (0<h<k)%nat /\ CsrPathAliasWindow.run env s h k.
Proof.
 intros L old x n E N X Addr Writes R K h.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 pose proof (PipelineSeipOwner.contract _ _ _ _ _ L E R K) as G.
 pose proof (proj1 (proj1 (orb_false_iff _ _) N)) as IRQ.
 destruct (CsrPathGroupDone.system _ _ _ _ _ L E IRQ (proj1 G) X) as (t&m&O&_).
 pose proof (proj1 (CsrPathCompletion.seed _ _ _ _ _ _ _ P O)) as A.
 destruct (packet _ _ _ _ _ f L E N X Addr Writes R K) as [NZ [D _]].
 destruct (GprLast.final _ _ _ _ _ L E IRQ NZ D) as (u&b&p&j&B&Time&_&J&_).
 destruct (WbRobNonzero.unique _ _ _ _ _ _ _ _ _ P A B) as [<- <-].
 unfold h,old. rewrite (found _ _ _ _ J).
 split;[pose proof (proj1 J);lia|].
 destruct O as [[_ [C _]] _]. intros q Q. split;[|exact (proj1 (proj2 (C q ltac:(lia))))].
 pose proof (proj2 (proj1 (C q ltac:(lia)))) as Z.
 change (sfind 2 (env q)=NativeStore.value 1 1) in Z. unfold MatchDecodeBus.powered,LoadLogic.flag,word. rewrite Z. reflexivity.
Qed.
Lemma path init env s k i f :
 DutTrace.legal init env s (S k) -> let old:=fst(s k) in let x:=instruction s k old i in
 let n:=RobPhysical.index old i in
 Priority.event (env k) (env (S k)) old i -> LdEnable.trap old=false ->
 candidate x=true -> bitSlice x 20 32=CsrPathReadFamily.address f ->
 GprOrigin.destination (GprOrigin.source s k i) (RobFlags.exceptions old i) (CsrIrq.taken old)<>0 ->
 StqFastTypeQNoA.rv32im s k -> RobFlags.kind old i=7 ->
 ArbReplay.read s k i=sample s k i f.
Proof.
 intros L old x n E N X Addr Writes R K.
 destruct f as [f|[]| | ];
   first [exact (actual _ _ _ _ _ _ L E N X Addr Writes R K)
         |refine (PipelineZicsrProducer.path _ _ _ _ _ _ L E N X Addr Writes R K _);
          intros t m O0 j J C;exact I].
Qed.
End PipelineZicsrSample.
