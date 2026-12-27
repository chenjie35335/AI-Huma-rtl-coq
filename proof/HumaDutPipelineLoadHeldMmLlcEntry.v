From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutBus.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero.
From Huma Require Import HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutExMulCapture HumaDutCapture HumaDutExLoadResponse
 HumaDutMatchDecodeBus.

From Huma Require Import HumaDutFrame HumaDutSelect HumaDutPack HumaDutPtwNext HumaDutMatchPipeEdge HumaDutMatchFtqLogic
 HumaDutRobFlags HumaDutReadTree HumaDutPtwNextDirect HumaDutNpcDeepIqBranch HumaDutExMulMask.
Import Frame Select Pack.
From Huma Require Import HumaDutPipelineLoadHeldMmLlcEntryPins HumaDutPipelineLoadHeldMmLlcAdvance HumaDutStqWrite.
Module PipelineLoadHeldMmLlcEntry.
Import PipelineLoadHeldMmLlcEntryPins PipelineLoadHeldMmLlcAdvance.
Lemma allocated d st i: observed d st -> (i<8)%nat -> send st i=true -> flag st 268690=true.
Proof.
 intros H I T.
 pose proof (MatchFtqBus.same _ _ _ _ _ (LoadLogic.mux d st H 196854 250 1004 8 195856 (node 196925) (RV.lit 8 0)
   _ _ 0 ltac:(vm_compute;reflexivity) ltac:(lia)
   (tap_bit d st H 195856 250 53 ltac:(vm_compute;auto))
   (PhysicalPc.get d st H 196925 8 106 521 ltac:(vm_compute;auto)) ltac:(split;[lia|reflexivity]))) as M.
 assert (F:flag st 195856=true).
 { destruct (flag st 195856) in M |- *;[reflexivity|].
   change ((StqWrite.cut (word st 196854) (Z.of_nat i) 1=?1)=true) in T.
   rewrite M in T. clear - I T. do 8 (destruct i;[discriminate T|]);lia. }
 pose proof (PtwNext.lor d st H 195856 250 53 (node 195831) (node 195824) _ _
  ltac:(vm_compute;reflexivity) (tap_bit d st H 195831 198 311 ltac:(vm_compute;auto))
  (tap_bit d st H 195824 247 78 ltac:(vm_compute;auto))) as X.
 rewrite (ReadRoute.bit_value _ _ _ _ X),orb_true_iff in F.
 assert (G:flag st 195827=true).
 { destruct F as [F|F].
   - apply (PtwDirect.hit d st H 195831 198 311 195830 195188 123 489 197 212 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto)) in F as [F _].
     apply (PtwDirect.hit d st H 195830 123 489 195829 195801 120 211 117 531 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto)) in F as [F _].
     apply (PtwDirect.hit d st H 195829 120 211 195827 195828 117 464 16 181 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto)) in F as [F _].
     exact F.
   - apply (PtwDirect.hit d st H 195824 247 78 195823 195801 222 124 117 531 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto)) in F as [F _].
     apply (PtwDirect.hit d st H 195823 222 124 195813 195822 198 310 218 139 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto)) in F as [F _].
     apply (PtwDirect.hit d st H 195813 198 310 195812 195188 123 488 197 212 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto)) in F as [F _].
     apply (PtwDirect.hit d st H 195812 123 488 195811 195851 120 210 16 415 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto)) in F as [F _].
     apply (PtwDirect.hit d st H 195811 120 210 195827 268686 117 464 872 8 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto)) in F as [F _].
     exact F.
 }
 apply (PtwDirect.hit d st H 195827 117 464 195058 195825 67 298 111 532
  ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto)) in G as [G _].
 pose proof (PtwNext.land d st H 195058 67 298 (node 195057) (tap_expr 1 (Tap 268823 3 (Some 2) 872 145)) _ _
  ltac:(vm_compute;reflexivity) (tap_bit d st H 195057 16 413 ltac:(vm_compute;auto))
  (RobFlags.bit_at d st H (Tap 268823 3 (Some 2) 872 145) ltac:(vm_compute;repeat constructor;discriminate))) as Y.
 rewrite (ReadRoute.bit_value _ _ _ _ Y),andb_true_iff in G.
 exact (proj1 (PtwDirect.hit d st H 195057 16 413 268690 268687 872 12 872 9
  ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) (proj1 G))).
Qed.
Lemma origin init env s k i : DutTrace.legal init env s k -> (0<k)%nat -> (i<8)%nat ->
 flag (fst(s k)) (line i 268702)=true ->
 exists t,(0<t<k)%nat /\ flag (fst(s t)) 268690=true /\
 word (fst(s k)) (line i 268696)=word (fst(s t)) 268688 /\
 word (fst(s k)) (line i 268693)=word (fst(s t)) 268685.
Proof.
 induction k as [|k IH];intros L P I V;[lia|].
 destruct (step _ _ _ _ _ L I V) as [Power M].
 pose proof (DutEdge.previous _ _ _ _ L) as K.
 assert (J:(0<k)%nat).
 { destruct k;[rewrite (MatchPipeEdge.begin_reset _ _ _ _ K) in Power;discriminate|lia]. }
 destruct (send (fst(s k)) i) eqn:W.
 - destruct (Frame.at_edge _ _ _ _ K) as [d H].
   exists k. split;[lia|]. exact (conj (allocated d _ i H I W) M).
 - destruct M as (U&X&Y). destruct (IH K J I U) as (t&T&F&G&B).
   exists t. split;[lia|]. rewrite X,Y. exact (conj F (conj G B)).
Qed.
End PipelineLoadHeldMmLlcEntry.
