From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.

From Huma Require Import HumaDutLoadCore.

Import LoadLogic.

From Huma Require Import HumaDutStateNextProducer.

From Huma Require Import HumaDutBus.

From Huma Require Import HumaDutNpcDeepPartSource HumaDutExLoadMux HumaDutExLoadPaths HumaDutExLoadPackets HumaDutExLoadResponse HumaDutExLoadReplay HumaDutExLoadFinal HumaDutSqNextSignals HumaDutSqNextMonitors HumaDutLdOwnerLive HumaDutLdOwnerRead HumaDutStqWrite HumaDutReadZero HumaDutStq.
Module StqFastTypeQBHeldSeedMem.
Import Bus ReadZero ExLoadMux SqNextSensors.
Definition selected st n := exists r q, In r ports /\ LdOwnerLive.routes st r q /\
 StqWrite.flag_of st (grant r)=true /\ 0<=q<64 /\ LdOwnerRead.index st q=Z.of_nat n.
Definition together (pair:ExLoadMux.channel*ExLoadReplay.origin):=let ' (c,e):=pair in
 (exists r,In r ports /\ id (ld c)=Stq.id (grant r) /\
 forall st,pick st 7 (ExLoadResponse.number (fst (fst e)))=SqNextSignals.rob_tag st r) /\
 secondary (rob c)=ExLoadResponse.number (snd (fst e)).
Lemma connected c e: In (c,e) (List.combine ExLoadPaths.channels ExLoadFinal.sources) -> together (c,e).
Proof.
 refine (proj1 (Forall_forall together _) _ (c,e)).
 do 4 (constructor;[split;[|reflexivity];first [eexists;split;[left;reflexivity|split;reflexivity]|eexists;split;[right;left;reflexivity|split;reflexivity]|eexists;split;[right;right;left;reflexivity|split;reflexivity]|eexists;split;[right;right;right;left;reflexivity|split;reflexivity]]|]);constructor.
Qed.
Lemma trace init env s j n a z :
 DutTrace.legal init env s j -> StateNextProducer.mem_result (fst(s j)) n a z ->
 selected (fst(s j)) n \/ NpcDeepPartSource.read_sc (fst(s j)) n.
Proof.
 intros L (c&e&p&M&_&Y&_&_&X&_).
 destruct (connected _ _ M) as [[r [I [G J]]] Q].
 assert (W:pick (fst(s j)) 7 (ExLoadResponse.number p)=Z.of_nat n).
 { rewrite <-X,Z2Nat.id;[reflexivity|].
   unfold pick. destruct (Bus.offset _) as [o|] eqn:T.
   - exact (proj1 (bitSlice_bounds o (o+7) _)).
   - unfold ExLoadResponse.number,ExLoadResponse.part in T. destruct (ExLoadResponse.is_load p);discriminate. }
 unfold ExLoadPackets.route in Y.
 destruct (flag (fst(s j)) (id (ld c))) eqn:E.
 - inversion Y;subst p. left. destruct (LdOwnerLive.read_port _ _ _ _ _ L I) as (q&D&B&Z&_).
   exists r,q. split;[exact I|]. split;[exact D|]. split;[unfold StqWrite.flag_of;rewrite <-G;exact E|].
   split;[exact B|]. rewrite <-Z,<-J. exact W.
 - destruct (flag (fst(s j)) (id (sc c))) eqn:F;[|discriminate].
   inversion Y;subst p. right. exists c. split;[exact (in_combine_l _ _ _ _ M)|].
   split;[exact E|]. split;[exact F|]. rewrite Q. exact W.
Qed.
End StqFastTypeQBHeldSeedMem.
