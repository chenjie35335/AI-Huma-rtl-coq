From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutReadZero HumaDutPc HumaDutFetchLine.
Import Bus Pack Select ReadZero.
From Huma Require Import HumaDutDest HumaDutFtqPcIndex HumaDutReadBank HumaDutCapture HumaDutCapture0 HumaDutEdge HumaDutEdgeRetire.
Import FtqPcIndex.
From Huma Require Import HumaDutMatchFtq HumaDutMatchFtqView HumaDutMatchFtqLatch
  HumaDutMatchFtqLogic HumaDutMatchFtqMask HumaDutMatchFtqEdge HumaDutStqPack HumaDutLoadCore.
Import MatchFtq MatchFtqBus MatchFtqMask MatchFtqEdge.
From Huma Require Import HumaDutMatchDiagTrace HumaDutStq.
Import StqPack LoadLogic MatchFtq.
From Huma Require Import HumaDutCsrIrq HumaDutRobDoneGrant HumaDutMatchFront HumaDutMatchF2B HumaDutMatchF2BMask HumaDutMatchF2BRead HumaDutMatchF2BEdge HumaDutMatchHold HumaDutMatchSource.
From Huma Require Import HumaDutIqCount HumaDutIqCountEdge HumaDutMatchDecodeBus.
From Huma Require Import HumaDutReadRoute.
From Huma Require Import HumaDutFrontCount HumaDutFrontCountEdge HumaDutMatchPipeEdge.
From Huma Require Import HumaDutPtabCount.

From Huma Require Import HumaDutPtabCredit HumaDutPtabIssue HumaDutPtabPipeline HumaDutPtabCountEdge
 HumaDutFaCount HumaDutFaFlow HumaDutNpcDeepJalFaShape HumaDutPtabFlow HumaDutWbRobRetained.

From Huma Require Import HumaDutPipelineAdjacentLaunchGate HumaDutFaSafe HumaDutPtabBound HumaDutFifoHistory
 HumaDutFrontPacket HumaDutFrontIq.
Module PipelineFrontFirst.
Import MatchDecodeBus MatchFront PtabCredit PtabCount.

Lemma hold init env s y p: DutTrace.legal init env s (S y) -> (0<y)%nat ->
 powered (env y)=true -> clear (cycle s y)=false -> IqCount.take (cycle s y)=false ->
 PtabFlow.source s y=Some p -> PtabFlow.source s (S y)=Some p.
Proof.
 intros L B G C T V.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (Frame.at_edge _ _ _ _ P) as [d O].
 set (st:=cycle s y).
 assert (W:take st=false) by (rewrite (PtabFlow.synchronized d st O);exact T).
 assert (Y:write_ptr st=(read_ptr st+size st) mod 16 /\ size st<=15).
 { unfold st. destruct y;[lia|]. exact (conj (proj1 (PtabFlow.maintained _ _ _ _ P)) (PtabBound.capacity _ _ _ _ P)). }
 destruct Y as [Y N].
 assert (X:0<=size st) by exact (proj1 (proj1 (PhysicalPc.get _ _ O 268346 5 871 1083 ltac:(vm_compute;auto)))).
 assert (Q:0<=read_ptr st<16) by exact (proj1 (PhysicalPc.get _ _ O 268363 4 871 1100 ltac:(vm_compute;auto))).
 destruct (PtabCountEdge.transition _ _ _ _ L) as [A [D _]].
 change (size (cycle s (S y))=if powered (env y) then count st else 0) in A.
 change (read_ptr (cycle s (S y))=if powered (env y) then hd st else 0) in D.
 fold st in C. rewrite G in A,D. unfold count in A. unfold hd in D.
 rewrite C,W in A,D. cbn [Z.b2z] in A,D. rewrite Z.add_0_r,Z.mod_small in D by lia.
 pose proof (PtabBound.number (push st)). rewrite Z.mod_small in A by lia.
 unfold PtabFlow.source in *. cbv zeta in V|-*. fold st in V.
 assert (U:0<size (cycle s (S y))).
 { destruct (size st=?0) eqn:E;[|apply Z.eqb_neq in E;lia].
   destruct (push st);[cbn [Z.b2z] in A;lia|discriminate]. }
 rewrite (proj2 (Z.eqb_neq (size (cycle s (S y))) 0) ltac:(lia)),D.
 cbn [PtabFlow.stored]. fold st.
 destruct (size st=?0) eqn:E.
 - apply Z.eqb_eq in E. rewrite E,Z.add_0_r,Z.mod_small in Y by lia.
   rewrite Y,Z.eqb_refl,andb_true_r. destruct (push st);[exact V|discriminate].
 - apply Z.eqb_neq in E. assert (M:read_ptr st<>write_ptr st).
   { intro K. rewrite <-K in Y. pose proof (Z.div_mod (read_ptr st+size st) 16 ltac:(lia)). lia. }
   now rewrite (proj2 (Z.eqb_neq _ _) M),andb_false_r.
Qed.
Lemma start init env s y: DutTrace.legal init env s (S y) -> powered (env y)=true ->
 (clear (cycle s y)=true \/ (size (cycle s y)=0 /\ r0 (cycle s y)=false /\ r1 (cycle s y)=false)) ->
 size (cycle s (S y))=0 /\ r1 (cycle s (S y))=false /\ r0 (cycle s (S y))=FaCount.push (cycle s y).
Proof.
 intros L G C. destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 destruct (PtabPipeline.capture _ _ _ _ L) as [X Y]. rewrite G in X,Y.
 pose proof (proj1 (PtabCountEdge.transition _ _ _ _ L)) as A. rewrite G in A.
 change (size (cycle s (S y))=count (cycle s y)) in A.
 change (r0 (cycle s (S y))=flag (cycle s y) 168251) in X.
 change (r1 (cycle s (S y))=flag (cycle s y) 172921) in Y.
 destruct (PtabIssue.pins d (cycle s y) H) as [P Q].
 rewrite A,X,Y,Q,(FaFlow.issue d (cycle s y) H).
 unfold count. unfold take. change (flag (cycle s y) 158766) with (push (cycle s y)).
 rewrite P. destruct C as [U|(U&V&W)].
 - rewrite U. rewrite !andb_false_r. repeat split.
 - rewrite U,V,W. destruct (clear (cycle s y)),(flag (cycle s y) 158759);repeat split.
Qed.

Lemma issued init env s k p y: DutTrace.legal init env s k -> PtabFlow.source s k=Some p ->
 (0<y<=k)%nat -> size (cycle s y)=0 -> r1 (cycle s y)=false -> r0 (cycle s y)=true ->
 (forall v,(y<=v<=k)%nat -> clear (cycle s v)=false) ->
 (forall v,(y<=v<k)%nat -> powered (env v)=true) ->
 (forall v,(y<=v<k)%nat -> IqCount.take (cycle s v)=false) -> p=S y.
Proof.
 intros L O B U V W C G T.
 pose proof (WbRobRetained.prefix _ _ _ _ y L ltac:(lia)) as P.
 destruct (Frame.at_edge _ _ _ _ P) as [d H].
 destruct (PtabIssue.pins d (cycle s y) H) as [A D].
 rewrite V in A. cbn [andb] in A.
 assert (Y:(y<k)%nat).
 { destruct (Nat.eq_dec y k) as [<-|R];[|lia].
   unfold PtabFlow.source in O. rewrite U,A in O;discriminate. }
 pose proof (WbRobRetained.prefix _ _ _ _ (S y) L ltac:(lia)) as Q.
 pose proof (proj1 (PtabCountEdge.transition _ _ _ _ Q)) as F.
 pose proof (proj2 (PtabPipeline.capture _ _ _ _ Q)) as X.
 rewrite (G y ltac:(lia)) in F,X.
 change (r1 (cycle s (S y))=flag (cycle s y) 172921) in X.
 rewrite D,W,(C y ltac:(lia)),(PipelineAdjacentLaunchGate.cancel d (cycle s y) H V) in X.
 change (size (cycle s (S y))=count (cycle s y)) in F.
 unfold count in F. rewrite (PtabFlow.synchronized d (cycle s y) H),(T y ltac:(lia)),U,A,(C y ltac:(lia)) in F.
 assert (E:PtabFlow.source s (S y)=Some (S y)).
 { destruct (Frame.at_edge _ _ _ _ Q) as [d1 H1].
   unfold PtabFlow.source. cbv zeta. rewrite F,(proj1 (PtabIssue.pins d1 (cycle s (S y)) H1)),X,(C (S y) ltac:(lia)). reflexivity. }
 assert (All:forall i,(S y<=i<=k)%nat -> PtabFlow.source s i=Some (S y)).
 { intros i. induction i as [|i IH];intro I;[lia|].
   destruct (Nat.eq_dec i y) as [->|Z];[exact E|].
   apply (hold _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ (S i) L ltac:(lia)) ltac:(lia)
    (G i ltac:(lia)) (C i ltac:(lia)) (T i ltac:(lia)) (IH ltac:(lia))). }
 specialize (All k ltac:(lia)). congruence.
Qed.
Theorem first init env s j q h k t p x:
 DutTrace.legal init env s j -> FrontPacket.path env s j q h k t p ->
 (0<x<=k)%nat -> clear (cycle s x)=true ->
 (forall v,(x<v<=k)%nat -> clear (cycle s v)=false) ->
 (forall v,(x<=v<k)%nat -> powered (env v)=true) ->
 (forall v,(x<=v<k)%nat -> IqCount.take (cycle s v)=false) ->
 p=if FaCount.size (cycle s x)=?15 then S (S (S x)) else S (S x).
Proof.
 intros L (_&J&_&_&A&_&_&O) B Y C G T.
 pose proof (WbRobRetained.prefix _ _ _ _ k L ltac:(lia)) as K.
 destruct (Frame.at_edge _ _ _ _ K) as [d H].
 pose proof (FrontIq.taken d (cycle s k) H (FrontIq.issued _ _ _ _ A)) as V.
 rewrite <- (PtabFlow.synchronized d (cycle s k) H) in V.
 pose proof (proj1 (PtabFlow.permits _ V)) as NC.
 assert (E:(x<k)%nat) by (destruct (Nat.eq_dec x k);[subst;congruence|lia]).
 pose proof (WbRobRetained.prefix _ _ _ _ (S x) K ltac:(lia)) as P.
 destruct (start _ _ _ _ P (G x ltac:(lia)) (or_introl Y)) as (U&R&S0).
 pose proof (DutEdge.previous _ _ _ _ P) as P0.
 destruct (Frame.at_edge _ _ _ _ P0) as [d0 H0].
 assert (Bounds:0<=FaCount.size (cycle s x)<16).
 { destruct x;[lia|exact (NpcDeepJalFaShape.bounds _ _ _ _ P0)]. }
 rewrite (PipelineAdjacentLaunchGate.pulse d0 (cycle s x) H0 Bounds (or_introl Y)) in S0.
 destruct (FaCount.size (cycle s x)=?15) eqn:Full.
 2:{ exact (issued _ _ _ _ _ (S x) K O ltac:(lia) U R S0 ltac:(intros;apply C;lia)
       ltac:(intros;apply G;lia) ltac:(intros;apply T;lia)). }
 destruct (Frame.at_edge _ _ _ _ P) as [d1 H1].
 assert (D:(S x<k)%nat).
 { destruct (Nat.eq_dec (S x) k) as [<-|D];[|lia].
   unfold PtabFlow.source in O. cbv zeta in O. rewrite U,(proj1 (PtabIssue.pins d1 (cycle s (S x)) H1)),R in O. discriminate. }
 pose proof (WbRobRetained.prefix _ _ _ _ (S (S x)) K ltac:(lia)) as P2.
 assert (Empty:FaCount.size (cycle s (S x))=0).
 { pose proof (FaCount.transition _ _ _ _ P) as Z. rewrite (G x ltac:(lia)) in Z.
   change (FaCount.size (cycle s (S x))=FaCount.count (cycle s x)) in Z.
   rewrite Z,(FaSafe.update d0 (cycle s x) H0 ltac:(lia)),Y,<-(FaFlow.issue d0 (cycle s x) H0),
    (PipelineAdjacentLaunchGate.pulse d0 (cycle s x) H0 Bounds (or_introl Y)),Full. reflexivity. }
 pose proof (or_intror (A:=clear (cycle s (S x))=true)
   (conj U (conj S0 R))) as Zero.
 destruct (start _ _ _ _ P2 (G (S x) ltac:(lia)) Zero) as (U2&R2&S2).
 rewrite (PipelineAdjacentLaunchGate.pulse d1 (cycle s (S x)) H1 ltac:(lia) Zero),Empty in S2.
 exact (issued _ _ _ _ _ (S (S x)) K O ltac:(lia) U2 R2 S2 ltac:(intros;apply C;lia)
      ltac:(intros;apply G;lia) ltac:(intros;apply T;lia)).
Qed.
End PipelineFrontFirst.
