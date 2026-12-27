From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutSelect HumaDutBus HumaDutInput.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero.
From Huma Require Import HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.

From Huma Require Import HumaDutArbBus.

From Huma Require Import HumaDutExMulCapture HumaDutExLoadBits HumaDutExLoadResponse
 HumaDutMatchDecodeBus.

Import ExMulCapture.

From Huma Require Import HumaDutRobFlags HumaDutReclaim HumaDutStatusBits HumaDutWbRobRetained.
Import WbRobRetained.

From Huma Require Import HumaDutPipelineFillView.
Import PipelineFillView.

From Huma Require Import HumaDutPipelineFillDelay HumaDutPipelineFillSend.
Import PipelineFillSend.

From Huma Require Import HumaDutStqWrite.

From Huma Require Import HumaDutPipelineFillUp.
Import PipelineFillUp.
From Huma Require Import HumaDutPipelineFillPending.
Import ArbBus PipelineFillPending.
From Huma Require Import HumaDutPipelineFillDispatch HumaDutMatchFtqLogic.
Import PipelineFillDispatch.
Module PipelineFillFlow.
Definition stolen st:=flag st 194556 && Z.testbit (word st 194577) 1243.
Definition selected st:=flag st 194603 && Z.testbit (word st 194599) 4.
Section Signals.
Variables d st:State.
Hypothesis H:observed d st.
Lemma top:Z.testbit (word st (id pre)) 1243=occupied st && negb (stolen st).
Proof.
 destruct PipelineFillDispatch.pins as (V&A&B&D&E&F&_).
 pose proof (evaluate _ _ _ H V) as Q.
 assert (U:Z.testbit (val st bus) 1243=occupied st).
 { pose proof (ArbBus.slice d st bus 1243 1 (Some (direct v 1)) H V ltac:(lia) ltac:(lia)
    ltac:(change (1243+1<=1244);lia) eq_refl) as R.
   unfold StqWrite.cut in R. rewrite <-Reclaim.extract,R by lia. reflexivity. }
 pose proof (ExLoadBits.drive _ _ H _ 1244 _ _ ltac:(lia) D
   (ExLoadBits.inverted _ _ _ _ _ (ExLoadBits.sized _ _ 1244 _ _ ltac:(lia)
     (ExLoadBits.from_good _ _ _ (op removed) _ (PhysicalPc.get _ _ H _ _ _ _ B)))) 1243 ltac:(lia)) as Z0.
 pose proof (ExLoadBits.drive _ _ H _ 1244 _ _ ltac:(lia) E
   (ExLoadBits.conjunction _ _ _ _ _ _ _ (ExLoadBits.from_good _ _ _ _ _ Q)
    (ExLoadBits.from_good _ _ _ (op mask) _ (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ D)))) 1243 ltac:(lia)) as K.
 unfold ExLoadBits.test in K,Z0.
 rewrite (ExLoadResponse.conditional _ _ H _ 1244 _ _ _ _ _ _ ltac:(lia) F
   (tap_bit _ _ H _ _ _ A) (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ E)) Q).
 change (stolen st) with (flag st (id preempt) && Z.testbit (word st (id removed)) 1243).
 destruct (flag st (id preempt)).
 - rewrite K,Z0,U. reflexivity.
 - rewrite U,andb_false_l. destruct (occupied st);reflexivity.
Qed.
Lemma trace:routed d st -> prior st=occupied st && negb (stolen st) && negb (selected st).
Proof.
 intro P. destruct PipelineFillDispatch.pins as (_&_&_&_&_&F&A&B&C&D&E&T&Y&G).
 pose proof (cat d st (op high) (op low) 622 622 _ _ ltac:(lia) ltac:(lia)
   (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ E)) (PhysicalPc.get _ _ H _ _ _ _ Y)) as J.
 unfold prior. rewrite (ExLoadResponse.conditional _ _ H _ 1244 _ _ _ _ _ _ ltac:(lia) G
   (tap_bit _ _ H _ _ _ A) J (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ F))).
 change (selected st) with (flag st (id dispatch) && Z.testbit (word st (id chosen)) 4).
 pose proof (tap_bit _ _ H _ _ _ A) as U.
 destruct (flag st (id dispatch)).
 - rewrite StatusBits.part_bit by lia.
   change (Z.testbit (word st (id high)) 621 = occupied st && negb (stolen st) && negb (true && Z.testbit (word st (id chosen)) 4)).
   destruct (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ D)) as [R S0].
   pose proof (Select.mux_value _ _ H _ _ _ _ _ _ _ _ E ltac:(lia) R U S0 (P _ _ _ T)) as Q.
   rewrite (MatchFtqBus.same _ _ _ _ _ (conj R Q)),
    (ExLoadResponse.conditional _ _ H _ 622 _ _ _ _ 0 _ ltac:(lia) D (RobFlags.bit_at _ _ H _ B)
      ltac:(split;[split;[lia|apply Z.pow_pos_nonneg;lia]|reflexivity]) (Bus.good_tap _ _ H 622 _ ltac:(lia) C)).
   assert (X:(pick st 1 (t chosen 6 4)=?1)=Z.testbit (word st (id chosen)) 4) by (exact (Reclaim.extract _ 4 ltac:(lia))).
   rewrite X. destruct (Z.testbit (word st (id chosen)) 4).
   + rewrite Z.bits_0,andb_false_r. reflexivity.
   + change (Z.testbit (StqWrite.cut (word st (id pre)) 622 622) 621 = occupied st && negb (stolen st) && true).
     unfold StqWrite.cut. rewrite bitSlice_alt by lia. unfold bitSlice'.
     rewrite Z.mod_pow2_bits_low,<-Z.shiftr_div_pow2,Z.shiftr_spec,andb_true_r by lia. exact top.
 - cbn [andb negb]. rewrite andb_true_r. exact top.
Qed.
End Signals.
Theorem moved init env s j:DutTrace.legal init env s (S j) ->
 MatchDecodeBus.powered (env j)=true ->
 let st:=fst(s j) in occupied (fst(s(S j)))=
 (ack (fst(s(S j))) || (occupied st && negb (stolen st) && negb (selected st))).
Proof.
 intros L R. cbv zeta. rewrite (PipelineFillPending.step _ _ _ _ L R).
 destruct (DutInput.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H [A K]]].
 rewrite (trace _ _ H);[reflexivity|].
 intros f p n U. unfold input_at in U.
 destruct (row_at inputs p n) as [[z w b a e]|] eqn:E; [|contradiction].
 destruct a; [contradiction|]. change (z=f) in U. subst f.
 destruct (K _ _ _ E) as [u [_ V]]. eexists. exact (eq_trans (A _ _ _ E) V).
Qed.
Theorem waiting init env s j k t u:
 DutTrace.legal init env s j -> (forall x,(k<=x<=j)%nat -> held (fst(s x))) ->
 (k<t<=u /\ u<=j)%nat -> ack (fst(s t))=true ->
 (forall x,(t<=x<u)%nat -> stolen (fst(s x))=false /\ selected (fst(s x))=false) ->
 occupied (fst(s u))=true.
Proof.
 intros L W. induction u as [|u IH];[lia|]. intros T A N.
 pose proof (moved _ _ _ _ (prefix _ _ _ _ (S u) L ltac:(lia))
   (PipelineFillDelay.power _ _ _ _ _ L W u ltac:(lia))) as E.
 rewrite E. destruct (Nat.eq_dec t (S u)) as [->|D];[rewrite A;reflexivity|].
 destruct (N u ltac:(lia)) as [X Y]. rewrite (IH ltac:(lia) A (fun x B=>N x ltac:(lia))),X,Y. destruct (ack (fst(s(S u))));
 reflexivity.
Qed.
End PipelineFillFlow.
