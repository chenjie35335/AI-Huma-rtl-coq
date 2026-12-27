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

From Huma Require Import HumaDutPipelineSyncWire HumaDutPipelineLoadPfPort HumaDutPipelineLoadPfCheck HumaDutPipelineTrapDiagPorts HumaDutNpcDeepQuiet HumaDutNpcDeepPulse HumaDutPtwNextDrobCheck HumaDutNpcDeepLdEval HumaDutStqFastTypeQPulse HumaDutStq HumaDutStqWrite HumaDutWbRobMask HumaDutWbRobCapture.
From Huma Require Import HumaDutGprPermitPins HumaDutMatchFtqLogic HumaDutExLoadMux.
Module PipelineSyncDrive.
Import ReadZero NpcDeepPartWinner NpcDeepJointOther WbRobRest NpcDeepPartTable NpcNextOther PipelineSyncWire.
Definition active st n b :=
 flag st (id (WbRobLanes.pulse (PipelineLoadPfPort.lane b)))=true /\
 word st (id (WbRobLanes.address (PipelineLoadPfPort.lane b)))=Z.of_nat n.
Definition fires st n b :=
 if Nat.ltb b 10 then active st n b
 else flag st (Stq.id (fst (StqFastTypeQPulse.gate (b-10) n)))=true.
Definition value_at st b:=word st (id (port b)).
Lemma enabled d st n b a : observed d st -> (n<128)%nat -> (6<=b<13)%nat ->
 gate n b a=true -> flag st a=true -> fires st n b.
Proof.
 intros H N B. unfold gate,fires. destruct (Nat.ltb_spec b 10) as [K|K].
 - intro V. apply existsb_exists in V as (u&T&M). rewrite andb_true_iff,!Z.eqb_eq in M. destruct M as [<- M].
   destruct (PipelineLoadPfPort.connected _ _ (conj (proj1 B) K) M) as [_ [C A]].
   pose proof (WbRobLoadRows.member n u N T) as F.
   unfold WbRobLanes.checked in F. rewrite A in F. destruct F as [B0 C0].
   destruct (WbRobLoadFire.valid u) as [_ [V U]].
   pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ C0 (tap_bit _ _ H _ _ _ U)
     (WbRobLoadFire.compare _ _ H _ _ _ B0 V N)) as Y.
   rewrite (ReadRoute.bit_value _ _ _ _ Y),andb_true_iff,Z.eqb_eq,C. auto.
 - rewrite Z.eqb_eq. intros <-. auto.
Qed.
Lemma ordinary init env s j n x p: DutTrace.legal init env s (S j) -> (n<128)%nat ->
 nth_error NpcNextLowTable.table n=Some x -> In p (nodes x) ->
 NpcNextOrigin.writes (fst(s(S j))) p=true -> ctrl p=None.
Proof.
 intros L N X T W. set (st:=fst(s(S j))) in *.
 destruct (NpcDeepPulse.direct p) eqn:K.
 { pose proof (NpcDeepQuiet.all_rows _ _ _ _ L _ _ NpcDeepPulse.connected x (nth_error_In _ _ X) p
     (proj2 (filter_In _ _ _) (conj T K))) as Q. exact (False_rect _ (Bool.diff_true_false (eq_trans (eq_sym W) Q))). }
 rewrite <- (firstn_skipn 10 (nodes x)) in T. apply in_app_or in T as [I|I].
 2:{ pose proof (proj1 (Forall_forall _ _) (proj1 (Forall_forall _ _) NpcDeepJointOther.tables _ (nth_error_In _ _ X)) _ I
       ltac:(unfold NpcDeepPulse.keep;rewrite K;reflexivity)) as A.
     unfold NpcNextGates.unconditional in A. destruct (ctrl p);[discriminate|reflexivity]. }
 assert (In0:In p (retained x)) by (apply filter_In;split;[exact I|unfold NpcDeepPulse.keep;now rewrite K]).
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (NpcNextGates.entry _ _ _ _ _ _ _ n _ _ table X
   (nth_error_nth' (seq 0 128) 0%nat ltac:(rewrite length_seq;exact N))) as G.
 rewrite seq_nth in G by lia. cbn [Nat.add] in G.
 assert (J:In (NpcDeepPartTable.pins p) (routed n)) by (rewrite <-G;apply in_map;exact In0).
 unfold routed in J. apply in_app_or in J as [J|J].
 - apply in_map_iff in J as ([[w [l r]] k]&Eq&T).
   pose proof (proj1 (Forall_forall _ _) (int_lanes st (NpcDeepPartWinner.all _ _ _ _ L)) _ T) as P.
   change (blocks st (id (WbRob.completion w)) k) in P.
   unfold NpcDeepPartTable.pins in Eq. cbn [fst snd] in Eq. unfold NpcNextOrigin.writes in W.
   destruct (NpcNextOther.ctrl p) as [c|];[|discriminate].
   injection Eq as A B. rewrite <-A,<-B in W.
   rewrite (WbRobSelect.exact_row d st w l r (Z.of_nat n) H (assigned _ _ _ _ T) ltac:(lia)),!andb_true_iff in W.
   destruct W as [[Y _] Z]. rewrite (P Y) in Z. discriminate.
 - apply in_map_iff in J as (u&Eq&_). unfold NpcDeepPartTable.pins in Eq. destruct (ctrl p);[discriminate|reflexivity].
Qed.
Import PipelineLoadPfCheck NpcDeepLdEval.
Lemma raw l w e : drives_b (PtwDrobCheck.cache cells ps) l w e=true -> drives l w e.
Proof. intro D. apply drives_ok in D. unfold WbRobMask.eqn_at in D. rewrite PtwDrobCheck.cache_ok in D. exact D. Qed.
Lemma get d st n b p t:observed d st -> Bus.routed d st -> (n<128)%nat -> (6<=b<13)%nat ->
 PipelineSyncWire.test (PtwDrobCheck.cache cells ps) (PtwDrobCheck.cache inputs [3;4;5;6;7]%nat) n b p t=true ->
 atwidth (pulse p) 1 -> flag st (id (pulse p))=true -> fires st n b /\ word st (id (payload p))=value_at st b.
Proof.
 destruct t as [[a x] y]. intros H U N B C A F. unfold PipelineSyncWire.test in C. rewrite !andb_true_iff in C.
 destruct C as [[[[G D] Y] Z] Ix].
 rewrite PtwDrobCheck.cache_ok in Ix.
 assert (InX:input_at (id (cell x)) (ReadZero.page (cell x)) (idx (cell x))).
 { unfold input_at. destruct (row_at inputs _ _) as [[j u zz [v|] z]|];try discriminate. now apply Z.eqb_eq. }
 destruct (U _ _ _ InX) as [z Vx].
 apply GprPermitFast.shape_ok in Z. unfold WbRobMask.shape in Z. rewrite PtwDrobCheck.cache_ok in Z.
 pose proof (proj2 (PhysicalPc.get _ _ H _ _ _ _ Z)) as Vy. split;[exact (enabled _ _ _ _ _ H N B G F)|].
 apply raw in D,Y.
 assert (At:atwidth (port b) 32).
 { assert (b=6%nat \/ b=7%nat \/ b=8%nat \/ b=9%nat \/ b=10%nat \/ b=11%nat \/ b=12%nat)
      as [->|[->|[->|[->|[->|[->| ->]]]]]] by lia;vm_compute;repeat constructor;discriminate. }
 pose proof (PhysicalPc.get d st H _ _ _ _ At) as [R V].
 assert (W:rd d st (id (cell a))=value 32 (value_at st b)).
 { apply (compute _ _ H _ _ _ _ _ _ Y). apply Pack.resize_same;[lia|exact R|].
   unfold ev,op,node. cbn [evalExpr]. unfold rd in V. unfold rd in Vy. rewrite V,Vy. reflexivity. }
 assert (E:PhysicalGuard.read d st (id (pulse p)) true).
 { rewrite <-F. exact (tap_bit _ _ H _ _ _ A). }
 apply (MatchFtqBus.same d st _ 32 _). split;[exact R|].
 apply (compute _ _ H _ _ _ _ _ _ D). apply Pack.resize_same;[lia|exact R|].
 unfold ev,op,node. cbn [evalExpr]. unfold PhysicalGuard.read in E. unfold rd in W,Vx. rewrite E,W,Vx. reflexivity.
Qed.
Import PipelineTrapDiagPorts.
Lemma which st xs z y : lower st xs z=Some y -> z=Some y \/ exists p, In p xs /\ NpcNextOrigin.writes st p=true /\ word st (id(payload p))=y.
Proof.
 revert z. induction xs as [|p xs IH];[auto|]. intros z V.
 destruct (IH _ V) as [W|(r&T&A&B)].
 - unfold update in W. destruct (NpcNextOrigin.writes st p) eqn:R;[|auto].
   injection W as W. right. exists p. repeat split;auto. now left.
 - right. exists r. split;[now right|auto].
Qed.
Lemma pin start xs p : valid start xs -> In p xs -> atwidth (pulse p) 1.
Proof. revert start. induction xs;[intros;contradiction|]. intros start [[X _] V] [<-|I];[exact X|exact (IHxs _ V I)]. Qed.
Theorem selected init env s j n y:DutTrace.legal init env s (S j) -> (n<128)%nat ->
 let st:=fst(s(S j)) in (forall l,NpcNextPort.hit st l (Z.of_nat n)=false) -> drive st n=Some y ->
 exists b,(6<=b<13)%nat /\ fires st n b /\ value_at st b=y.
Proof.
 intros L N st Off. destruct (NpcNextLowTable.lookup _ N) as (x&X&_&_&Valid&_).
 unfold drive,ports,branch. rewrite X,Off,Off.
 intro D. destruct (which _ (nodes x) None y D) as [Z|(p&T&W&P)];[discriminate|].
 destruct (In_nth_error _ _ T) as [b B].
 pose proof (ordinary _ _ _ _ _ _ _ L N X T W) as Ctrl.
 pose proof (proj1 (forallb_forall _ _) PipelineSyncWire.checked n ltac:(apply in_seq;lia)) as C.
 cbn beta in C. rewrite X in C. unfold PipelineSyncWire.row in C.
 pose proof (proj1 (forallb_forall _ _) C b ltac:(apply in_seq;split;[lia|rewrite Nat.add_0_l;apply nth_error_Some;rewrite B;discriminate])) as G.
 cbn beta in G. rewrite B in G. unfold PipelineSyncWire.line in G. rewrite Ctrl in G.
 rewrite !andb_true_iff,Z.leb_le,Z.ltb_lt in G. destruct G as [I M].
 unfold NpcNextOrigin.writes in W. rewrite Ctrl,andb_true_r in W.
 destruct (ExLoadMux.frame _ _ _ _ L) as (d&H&U).
 assert (R:(6<=b<13)%nat) by lia.
 destruct (get _ _ _ _ _ _ H U N R M (pin _ _ _ Valid T) W) as [F V].
 exists b. exact (conj R (conj F (eq_trans (eq_sym V) P))).
Qed.
End PipelineSyncDrive.
