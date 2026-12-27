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
From Huma Require Import HumaDutMatchFtq HumaDutMatchFtqLogic.
From Huma Require Import HumaDutWalkNextIqArray.
Import MatchFtqBus WalkIq.
From Huma Require Import HumaDutWalkNextIqMask HumaDutStqPack.
From Huma Require Import HumaDutWalkNextIqRead HumaDutArbBus HumaDutLoadCore HumaDutStqWrite HumaDutWalkNextIqFlat.
Import ArbBus LoadLogic.
From Huma Require Import HumaDutNpcDeepJalIqFields HumaDutNpcDeepFormats HumaDutNpcNextDirect HumaDutStatusBits HumaDutNpcNextField
 HumaDutArb HumaDutArbGate HumaDutNpcDeepIqBranch HumaDutNpc HumaDutCsrIrq HumaDutExMulMask.
Import ReadZero NpcDeepJalIqFields.
From Huma Require Import HumaDutNpcDeepJalIqPins HumaDutWbRobMask.
Import NpcDeepJalIqPins.
From Huma Require Import HumaDutNpcDeepJalIqCircuit.
Import NpcDeepJalIqCircuit.
From Huma Require Import HumaDutNpcDeepJalIqOffset HumaDutNpcDeepJalIqOrigin
 HumaDutNpcDeepJalIqTrace HumaDutNpcDeepJalIqGroup HumaDutMatchFront HumaDutWalkNextIqOrigin HumaDutWbRobRetained
 HumaDutNpcDeepJalPdControl HumaDutNpcDeepJalPdKind HumaDutNpcDeepJalPdVote HumaDutNpcDeepJalPdTarget HumaDutNpcDeepJalPdFirst
 HumaDutNpcDeepJalFifoBase HumaDutNpcDeepJalPath HumaDutNpcDeepJalFront HumaDutNpcDeepPickAssignment HumaDutRobDoneExecute
 HumaDutRobDoneEnqueue HumaDutGprOriginMatch HumaDutMatchExtract HumaDutMatchSource HumaDutStq HumaDutMatchDecodeBus.
Import MatchFront NpcDeepJalIqOrigin.
From Huma Require Import HumaDutNpcDeepJalIqClass HumaDutNpcDeepJalPdVector HumaDutReadRoute
 HumaDutNpcNextCond HumaDutRobDoneGrant HumaDutReclaim.
From Huma Require Import HumaDutNpcDeepJalFifoMux HumaDutNpcDeepJalFifoTrace HumaDutNpcDeepJalFifoBits HumaDutNpcDeepJalFifoEdge
 HumaDutPclenFifoRead HumaDutMatchHold HumaDutPclenFifoBus HumaDutPclenFifoData HumaDutFrontValidPins.


From Huma Require Import HumaDutNpcDeepJalIqTruncate HumaDutNpcDeepJalIqHeld HumaDutFrontPacket.
From Huma Require Import HumaDutNpcDeepJalIqStop HumaDutNpcDeepJalIqKeep HumaDutFrontStage HumaDutNpcDeepJalIqForward.

From Huma Require Import HumaDutNpcDeepJalIqFirst HumaDutNpcDeepJalIbRank
 HumaDutNpcDeepJalWriteHistory HumaDutNpcDeepJalWriteBus HumaDutPclenRead.
From Huma Require Import HumaDutPipelineFrontDirection HumaDutPipelineFrontPrefix HumaDutPipelineFrontContiguous HumaDutNpcDeepJalIqAbsent HumaDutWalkNextIqLine HumaDutWalkNextBareGroup HumaDutReadTree HumaDutRobFlags.

From Huma Require Import HumaDutMatchPipeEdge HumaDutMatchF2BEdge HumaDutMatchF2BRead HumaDutMatchFtqEdge
 HumaDutIqCount HumaDutIqOccupied HumaDutPtabCount HumaDutFrontCount HumaDutFrontCountEdge HumaDutFrontOccupied
 HumaDutFrontFlow HumaDutFrontCarryValid HumaDutCacheFlush HumaDutPipelineWriteEmpty HumaDutFrontIq
 HumaDutWalkNextIqLookup HumaDutNpcDeepJalIbAgeLive HumaDutNpcDeepJalIbAgePush HumaDutNpcDeepJalIbAgeTail
 HumaDutNpcDeepJalIbAgeNext HumaDutRobDoneEnqueue HumaDutRobDoneTally.
Import MatchFront MatchDecodeBus FrontCount.

Module PipelineFrontAdjacentQueue.
Definition emit st:=flag st 158776.
Lemma pins d st : observed d st ->
 emit st=(take st || flag st 158769) /\
 flag st 158769=(MatchHold.ready st && (size st=?0) && IqCount.take st) /\
 push st=(IqCount.take st && negb (flag st 158769)) /\
 (clear st=true -> IqCount.take st=false).
Proof.
 intro H. destruct (FrontFlow.split_send _ _ H) as [B F].
 rewrite <- (proj1 (FrontFlow.transfer _ _ H)) in B,F.
 pose proof (RobGrant.logical_not _ _ H 158772 14 105 260323 _ ltac:(vm_compute;reflexivity)
   (clearing _ _ H)) as C.
 pose proof (CsrIrq.land _ _ H 158773 96 131 158741 158772 _ _ ltac:(vm_compute;reflexivity)
   (tap_bit _ _ H 158741 57 316 ltac:(vm_compute;auto)) C) as R.
 pose proof (RobGrant.logical_not _ _ H 158774 64 55 173303 _ ltac:(vm_compute;reflexivity)
   (FrontCount.empty _ _ H)) as E.
 pose proof (CsrIrq.land _ _ H 158775 105 628 158773 158774 _ _ ltac:(vm_compute;reflexivity) R E) as G.
 pose proof (ReadRoute.bit_value _ _ _ _ (CsrIrq.lor _ _ H 158776 124 292 158775 158769 _ _
   ltac:(vm_compute;reflexivity) G (tap_bit _ _ H 158769 122 240 ltac:(vm_compute;auto)))) as Y.
 refine (conj Y (conj B (conj F _))). intro D.
 assert (K:IqCount.clear st=true) by (change (PtabCount.clear st=true);rewrite (CacheFlush.clear _ _ H);unfold clear in D;now rewrite D).
 unfold IqCount.take. now rewrite K,andb_false_r.
Qed.
Lemma granted d st: observed d st -> emit st=true -> MatchHold.ready st=true /\ clear st=false.
Proof.
 intros H T. destruct (pins _ _ H) as (E&B&_&C). rewrite E,B in T.
 unfold take in T. destruct (MatchHold.ready st);[|discriminate]. split;[reflexivity|].
 destruct (clear st) eqn:D;[rewrite (C eq_refl),!andb_false_r in T;discriminate|reflexivity].
Qed.
Fixpoint issued s j:=match j with O=>0|S i=>issued s i+Z.b2z (IqCount.take (cycle s i)) end.
Definition stable (env:nat->State) s k j :=
 forall a,(k<=a<j)%nat -> powered (env a)=true /\ clear (cycle s a)=false.
Definition history env s j i k :=
 (0<k<=j)%nat /\ IqCount.take (cycle s k)=true /\ stable env s k j /\
 issued s k=issued s j-size (cycle s j)+i.
Section Trace.
Variables (init:State) (env:nat->State) (s:nat->IFF).
Lemma balance a : DutTrace.legal init env s (S a) -> (0<a)%nat ->
 powered (env a)=true -> clear (cycle s a)=false ->
 issued s (S a)-size (cycle s (S a))=
 issued s a-size (cycle s a)+Z.b2z (emit (cycle s a)).
Proof.
 intros L A Y C. pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct a;[lia|]. pose proof (FrontFlow.capacity _ _ _ _ P) as W.
 destruct (Frame.at_edge _ _ _ _ P) as [d H]. destruct (pins d (cycle s (S a)) H) as (E&B&F&_).
 pose proof (proj1 (FrontCountEdge.transition _ _ _ _ L)) as N.
 change (size (cycle s (S (S a)))=if powered (env (S a)) then count (cycle s (S a)) else 0) in N.
 unfold count,take in N. rewrite Y,C,F,B in N. rewrite E,B. unfold take. rewrite C,N.
 change (issued s (S (S a))) with (issued s (S a)+Z.b2z (IqCount.take (cycle s (S a)))).
 set (st:=cycle s (S a)) in *.
 destruct (MatchHold.ready st),(size st=?0) eqn:Z,(IqCount.take st);
   cbn [andb negb orb Z.b2z] in *;first [apply Z.eqb_eq in Z|apply Z.eqb_neq in Z];rewrite Z.mod_small by lia;lia.
Qed.
Lemma entries j: DutTrace.legal init env s j -> (0<j)%nat ->
 forall i,0<=i<size (cycle s j) ->
 exists k,stored s j ((read_ptr (cycle s j)+i) mod 8)=Sent k /\ history env s j i k.
Proof.
 induction j as [|j IH];[lia|]. intros L J i I. pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (FrontCountEdge.transition _ _ _ _ L) as (N&R&_).
 fold (cycle s j) (cycle s (S j)) in N,R.
 destruct j as [|a];[rewrite (MatchPipeEdge.begin_reset _ _ _ _ P) in N;lia|].
 set (j:=S a) in *. set (st:=cycle s j) in *.
 destruct (powered (env j)) eqn:Y;[|lia].
 destruct (Frame.at_edge _ _ _ _ P) as [d H].
 destruct (clear st) eqn:C.
 { rewrite (proj2 (PipelineWriteEmpty.clean d st H C)) in N. lia. }
 pose proof (FrontFlow.capacity _ _ _ _ P) as W. fold j st in W.
 pose proof (proj1 (FrontOccupied.maintained _ _ _ _ P)) as T. fold j st in T.
 destruct (pins d st H) as (E&B&F&_).
 unfold count in N. unfold hd in R. rewrite C in N,R.
 assert (J0:(0<j)%nat) by lia.
 pose proof (balance _ L J0 Y C) as Q. fold st in Q.
 assert (V:0<=Z.b2z (push st)<=1) by (destruct (push st);cbn;lia).
 assert (U:0<=Z.b2z (take st)<=1 /\ Z.b2z (take st)<=size st).
 { unfold take. destruct (size st=?0) eqn:D;[rewrite andb_false_r;cbn;lia|].
   apply Z.eqb_neq in D. destruct (MatchHold.ready st),(clear st);cbn [andb negb Z.b2z];lia. }
 rewrite Z.mod_small in N by lia.
 set (h:=i+Z.b2z (take st)).
 assert (M:((read_ptr (cycle s (S j))+i) mod 8)=((read_ptr st+h) mod 8)).
 { rewrite R,Z.add_mod_idemp_l by lia. unfold h. f_equal;lia. }
 rewrite M. cbn [stored].
 change (MatchF2BEdge.writes (cycle s j) ((read_ptr st+h) mod 8)) with
   (push st && (((read_ptr st+h) mod 8)=?write_ptr st)).
 destruct (Z.eq_dec h (size st)) as [A|A].
 - assert (D:push st=true) by (destruct (push st);[reflexivity|unfold h in *;cbn [Z.b2z] in *;lia]).
   rewrite D,A,<-T,Z.eqb_refl. exists j. split;[reflexivity|].
   rewrite F,andb_true_iff,negb_true_iff in D. destruct D as [D Z].
   fold st. rewrite E,Z,orb_false_r in Q.
   unfold history. fold st. split;[lia|]. split;[exact D|]. split;[intros u L0;replace u with j by lia;exact (conj Y C)|]. unfold h in A. lia.
 - assert (D:push st && (((read_ptr st+h) mod 8)=?write_ptr st)=false).
   { destruct (push st) eqn:G;[|reflexivity].
     assert (W0:size st<8).
     { destruct (Z.eq_dec (size st) 8);[|lia].
       rewrite (proj1 (FrontFlow.transfer d st H)),(FrontFlow.blocked d st H e) in F. discriminate. }
     apply andb_false_iff. right. apply Z.eqb_neq. rewrite T. intro EQ.
     pose proof (Z.div_mod (read_ptr st+h) 8 ltac:(lia)).
     pose proof (Z.div_mod (read_ptr st+size st) 8 ltac:(lia)). unfold h in *;lia. }
   rewrite D. assert (D0:0<=h<size st) by (unfold h;lia).
   destruct (IH P J0 h D0) as (k&G&K&X&Z&Z0).
   exists k. split;[exact G|]. unfold history. split;[lia|]. split;[exact X|]. split.
   + intros u A0. destruct (Nat.eq_dec u j) as [->|M0];[exact (conj Y C)|apply Z;lia].
   + assert (A0:flag st 158769=false) by (rewrite B,(proj2 (Z.eqb_neq (size st) 0) ltac:(lia)),andb_false_r;reflexivity).
     rewrite E,A0,orb_false_r in Q. fold st in Z0. unfold h in *;lia.
Qed.

Theorem emitted j : DutTrace.legal init env s j -> (0<j)%nat -> emit (cycle s j)=true ->
 exists k,transfer s j=Sent k /\ history env s j 0 k.
Proof.
 intros L J E. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 set (st:=cycle s j) in *.
 destruct (pins d st H) as (O&B&_).
 unfold transfer. fold st. destruct (flag st 158769) eqn:D.
 - exists j. split;[reflexivity|]. unfold history. fold st.
   symmetry in B. rewrite !andb_true_iff,Z.eqb_eq in B. destruct B as [[_ M] Y].
   split;[lia|]. split;[exact Y|]. split;[intros u U;lia|lia].
 - destruct (FrontCarryValid.accepted d st H E D) as [C N].
   pose proof (proj1 (PhysicalPc.get _ _ H 268336 3 871 1073 ltac:(vm_compute;auto))) as R.
   change (0<=read_ptr st<8) in R.
   pose proof (proj1 (PhysicalPc.get _ _ H 268327 4 871 1064 ltac:(vm_compute;auto))) as M.
   change (0<=size st<16) in M.
   pose proof (entries j L J 0 ltac:(fold st;lia)) as K. fold st in K.
   rewrite Z.add_0_r,(Z.mod_small _ _ R) in K. exact K.
Qed.
End Trace.
End PipelineFrontAdjacentQueue.
