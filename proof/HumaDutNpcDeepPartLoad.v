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
From Huma Require Import HumaDutLoadCore HumaDutLoadDecode.
From Huma Require Import HumaDutLoadAddress.
Import LoadLogic.
From Huma Require Import HumaDutResult HumaDutDest HumaDutCsrIrq HumaDutReadRoute.
Import Result.
From Huma Require Import HumaDutReclaim HumaDutEdgeRetire.
From Huma Require Import HumaDutRobFlags HumaDutPriority HumaDutIrqWindow HumaDutEdge
 HumaDutRobDoneBase.
Import Done.
From Huma Require Import HumaDutRobDoneWinner HumaDutRobDoneGrant HumaDutRobDoneHead
 HumaDutRobDoneCursor HumaDutRobDoneCapacity HumaDutInput HumaDutRetire HumaDutWbBase.
From Huma Require Import HumaDutRobDoneExecute HumaDutRobDoneIssueData HumaDutNpcNextPacket HumaDutRobDoneIssue
 HumaDutNpcNextHistory HumaDutNpcNextOrigin HumaDutNpcNextPort HumaDutNpcNextLife
 HumaDutNpcNextProducer HumaDutWbRobRetained HumaDutStqWrite HumaDutArbBus HumaDutCapture HumaDutMatchExtract.
From Huma Require Import HumaDutNpcDeepLaunch HumaDutNpcNextBru HumaDutNpcNextCond.
From Huma Require Import HumaDutReadZero HumaDutExAluWinner HumaDutPrfEdge HumaDutPc.
From Huma Require Import HumaDutNpcDeepGate HumaDutNpcDeepRelay HumaDutExMulMask.
From Huma Require Import HumaDutNpcDeepPacket.
From Huma Require Import HumaDutNpcDeepPartWinner HumaDutNpcDeepJointOther HumaDutNpcNextLowTable HumaDutNpcNextGates
 HumaDutNpcNextOther HumaDutWbRob HumaDutWbRobSelect HumaDutWbRobLanes HumaDutWbRobLoadRows HumaDutWbRobLoadFire
 HumaDutWbRobRest HumaDutWbRobEdge HumaDutNpcDeepJointIsolation HumaDutNpcNextPending.
From Huma Require Import HumaDutNpcDeepPartTable.
Module NpcDeepPartLoad.
Import ReadZero NpcDeepPartWinner NpcDeepJointOther WbRobRest NpcDeepPartTable.
Theorem claims init env s j n : DutTrace.legal init env s (S j) ->
 (n<128)%nat -> let st:=fst (s (S j)) in writers st n=true -> WbRobLoadFire.claims st n.
Proof.
 intros L N st. unfold writers. destruct (NpcNextLowTable.lookup _ N) as (x&X&_). rewrite X.
 intro B. apply existsb_exists in B as (p&I&W).
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (NpcNextGates.entry _ _ _ _ _ _ _ n _ _ table X
   (nth_error_nth' (seq 0 128) 0%nat ltac:(rewrite length_seq;exact N))) as G.
 rewrite seq_nth in G by lia. cbn [Nat.add] in G.
 assert (J:In (pins p) (routed n)) by (rewrite <-G;apply in_map;exact I).
 unfold routed in J. apply in_app_or in J as [J|J].
 - apply in_map_iff in J as ([[w [l r]] k]&Eq&T).
   pose proof (proj1 (Forall_forall _ _) (int_lanes st (NpcDeepPartWinner.all _ _ _ _ L)) _ T) as P.
   change (blocks st (id (WbRob.completion w)) k) in P.
   unfold pins in Eq. cbn [fst snd] in Eq. unfold NpcNextOrigin.writes in W.
   destruct (NpcNextOther.ctrl p) as [c|];[|discriminate].
   injection Eq as A B. rewrite <-A,<-B in W.
   rewrite (WbRobSelect.exact_row d st w l r (Z.of_nat n) H (assigned _ _ _ _ T) ltac:(lia)),!andb_true_iff in W.
   destruct W as [[Y _] Z]. rewrite (P Y) in Z. discriminate.
 - apply in_map_iff in J as (u&Eq&T). apply filter_In in T as [T A].
   pose proof (WbRobLoadRows.member n u N T) as F.
   unfold WbRobLanes.checked in F. rewrite A in F. destruct F as [B C].
   unfold pins in Eq. unfold NpcNextOrigin.writes in W.
   destruct (NpcNextOther.ctrl p) as [c|];[discriminate|]. injection Eq as Eq.
   rewrite <-Eq in W. destruct (WbRobLoadFire.valid u) as [M [V U]].
   pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ C (tap_bit _ _ H _ _ _ U)
     (WbRobLoadFire.compare _ _ H _ _ _ B V N)) as K.
   unfold st in W. rewrite (ReadRoute.bit_value _ _ _ _ K),andb_true_r,andb_true_iff,Z.eqb_eq in W.
   exists (WbRobLanes.select_load u). exact (conj M W).
Qed.
Definition safe (s:nat->IFF) j n :=
 forall m,(m<j)%nat -> WbRobRetained.unallocated s m j n ->
 (forall p,(m<=p<j)%nat -> NpcNextPending.misses (fst(s p)) n) ->
 NpcNextOrigin.origin s m n<>None -> ~WbRobLoadFire.claims (fst(s m)) n.
Theorem reduce init env s j n : DutTrace.legal init env s j -> (n<128)%nat ->
 safe s j n -> NpcDeepJointIsolation.partial s j n.
Proof.
 intros L N A m B C D E. destruct m as [|m];[contradiction E;reflexivity|].
 destruct (writers (fst(s(S m))) n) eqn:W;[|reflexivity].
 exfalso. exact (A _ B C D E (claims _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ (S m) L ltac:(lia)) N W)).
Qed.
End NpcDeepPartLoad.
