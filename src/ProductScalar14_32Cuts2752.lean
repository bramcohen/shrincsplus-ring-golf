import ProductCuts2752
import Uniform2752FinalPProductFullLowV2
import Uniform2752FinalPProductCell14_32Defs

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

namespace Uniform2754.ChainDetailed.Product

set_option Elab.async false
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29

/-- 244-bit backward scalar continuation table `T_b(k')` for cell `14_32`. -/
def valT_14_32 (b k' : ℕ) : ℕ :=
  if natLeBool (b + 1) 12 then
    if natLeBool 6 b then
      if natLeBool 9 b then
        if natLeBool 10 b then
          if natLeBool 11 b then
            if natLeBool (k' + 1) 15 then
              if natLeBool 7 k' then
                if natLeBool 11 k' then
                  if natLeBool 13 k' then
                    if natLeBool 14 k' then
                      0x10000000000000000000000000000000000000000000000000000000000000
                    else
                      0x10000000000000000000000000000000000000000000000000000000000000
                  else
                    if natLeBool 12 k' then
                      0x10000000000000000000000000000000000000000000000000000000000000
                    else
                      0x10000000000000000000000000000000000000000000000000000000000000
                else
                  if natLeBool 9 k' then
                    if natLeBool 10 k' then
                      0x10000000000000000000000000000000000000000000000000000000000000
                    else
                      0x10000000000000000000000000000000000000000000000000000000000000
                  else
                    if natLeBool 8 k' then
                      0x10000000000000000000000000000000000000000000000000000000000000
                    else
                      0x10000000000000000000000000000000000000000000000000000000000000
              else
                if natLeBool 3 k' then
                  if natLeBool 5 k' then
                    if natLeBool 6 k' then
                      0x10000000000000000000000000000000000000000000000000000000000000
                    else
                      0x10000000000000000000000000000000000000000000000000000000000000
                  else
                    if natLeBool 4 k' then
                      0x10000000000000000000000000000000000000000000000000000000000000
                    else
                      0x335941c2c03028a5133514b5ab49bf5e5872469697c8d589d3d5025381530
                else
                  if natLeBool 1 k' then
                    if natLeBool 2 k' then
                      0x1373dce72b0c521e9055a8a5998facfc4a88df53d2679ac87ccdb56cc584c
                    else
                      0xcda88dfcc23465799e3253c87e1fc3c8128dfa4a681ea93fe30dbf108ba
                  else
                    0x558cafd24f7c86ed68a5278db81775b5f8b2233701a463b065ff8f839c
            else 0
          else
            if natLeBool (k' + 1) 15 then
              if natLeBool 7 k' then
                if natLeBool 11 k' then
                  if natLeBool 13 k' then
                    if natLeBool 14 k' then
                      0x485231e7c30b9fe398e7ea0d117836d3b4b65a50e4b137f823d89ad2404a2
                    else
                      0x31ea519910d86dce17eac210613ed9b6a2c22d9053b49c16c902304608d67
                  else
                    if natLeBool 12 k' then
                      0x21f7150c369c53037b00e25cc23f8abeabfc2c1b049216abb8a04fab07a8b
                    else
                      0x16ba61a613b7ed4f3a0b865ed1c36cf011949620e7dae0c930ee3c5e462ef
                else
                  if natLeBool 9 k' then
                    if natLeBool 10 k' then
                      0xee7ebcbc7b5e283a581684edff9d7a1479a1902217ba6d8bb5d1b151dcee
                    else
                      0x9899b36fe56cfb930308f5e6964a18df77bd5ea3bdaf3bac35f613d18902
                  else
                    if natLeBool 8 k' then
                      0x5ea5463cac5043f84edc42b9e704f4058646a28a24022e486707f9ea49de
                    else
                      0x385bb258990e3b25020756e110b20f6dc5a4d0d38117abd3c02463e0c0d6
              else
                if natLeBool 3 k' then
                  if natLeBool 5 k' then
                    if natLeBool 6 k' then
                      0x1fbd199db90de392c955bdcadedc2a5afb6b662ae7f5eba51959a6fb847c
                    else
                      0x107967358d85a837a471d96614647330d98836dd6b49c5c644fd3fe26fdb
                  else
                    if natLeBool 4 k' then
                      0x77facb29d7c89ba6de07fd42580a22a0de92a78482669c5c50528c7c7e4
                    else
                      0x2aba3a017483248f74c8b40b14c1ed70de1bf5fa7cd80ff6b0a7afd30ec
                else
                  if natLeBool 1 k' then
                    if natLeBool 2 k' then
                      0x87d62206af46ade41bcf88c759ab61b9a505876de43fa0331e05d63e13
                    else
                      0x43018e0e766e099db8238632b66f72a8d706ebb68f474ce9a9a9db0b8
                  else
                    0x1e24df02b007a5fd4772d0afcb57d78d70f77e88da34f29da677665
            else 0
        else
          if natLeBool (k' + 1) 15 then
            if natLeBool 7 k' then
              if natLeBool 11 k' then
                if natLeBool 13 k' then
                  if natLeBool 14 k' then
                    0x2878d3656c58aaf142620985a3f88acdb959c339a04ac876cdd2b3941a7
                  else
                    0x1b8bd12bed4199695cf83977534d20c063b9f39895c8f8e93eec5d3144e
                else
                  if natLeBool 12 k' then
                    0x1276151ef94753dd21ed3e1712869c889678d8a2a4af68f6b8a8e00068d
                  else
                    0xc25eb187ef5502e16031fb7525297f8d2f23361f1f76c1638b5a410992
              else
                if natLeBool 9 k' then
                  if natLeBool 10 k' then
                    0x7d1c113a839fa37cd6c051541261348cd63b347ac80a4452ccf82eb026
                  else
                    0x4e5f5fe1f60358a5c87a7de6e6e232ba31242a27bc1ba852eee2364b9a
                else
                  if natLeBool 8 k' then
                    0x2f715677d02e0c4bf87ea13de06d90949fe77aa49da28fbdf9785adfdf
                  else
                    0x1b774e56a147509f461866d97541c3b21f4915b2c9916672a8411cd592
            else
              if natLeBool 3 k' then
                if natLeBool 5 k' then
                  if natLeBool 6 k' then
                    0xef662752004dbb39a335ae8d4e97f5507514fe94281058e17ec511635
                  else
                    0x7760f923a0ef74ea0cc2b2677fa4924b75bab7367f4dc0be5d5cbe315
                else
                  if natLeBool 4 k' then
                    0x33ae93149b9024f68ff6615cd947af75596d5edc9d80dbbd876b6b6c2
                  else
                    0x113a361c3f59cc5b79363695d411ef52b673b80df598618a7fa935c43
              else
                if natLeBool 1 k' then
                  if natLeBool 2 k' then
                    0x3217e380dc95ccf6bb2ef1bc17902a7e7c9ef934103c9754d805d485
                  else
                    0x15cecbedf381128d605994d92e39d5c93e86c5918ff976f9ec2f59b
                else
                  0xab7a7f243aaf8b37052e0ce433b3f40ce8c74ee030a11493c17f
          else 0
      else
        if natLeBool 7 b then
          if natLeBool 8 b then
            if natLeBool (k' + 1) 15 then
              if natLeBool 7 k' then
                if natLeBool 11 k' then
                  if natLeBool 13 k' then
                    if natLeBool 14 k' then
                      0x10070d2d65433115de0dd3c438f6d81db82b9bf0df8920b5495630fa6
                    else
                      0xad8d8b28949a0054931cace727dc26f0aff762223326b46b34ad6e5e
                  else
                    if natLeBool 12 k' then
                      0x73a026ec1493c595f402fbaa76aabad7caad9e6bf2fa587df9720fe5
                    else
                      0x4b9c94696ac0c55d298e209dd97a0d11ce19b5e7a2e0402c7263c692
                else
                  if natLeBool 9 k' then
                    if natLeBool 10 k' then
                      0x3059159cc130eb99f87c04a569040901b35a633702e3a7f5d2758940
                    else
                      0x1e12e1a7188f692adc9695e06abaa5fbcb29f49a4a5d6871b127e718
                  else
                    if natLeBool 8 k' then
                      0x12113302b4135b9c2035e5883a5ca1b974f1bc60e4a6e7b91e57be27
                    else
                      0xa5f7d1b91b1888c137a0bcdc0b2b556297cc0b543fe0bb0154acad2
              else
                if natLeBool 3 k' then
                  if natLeBool 5 k' then
                    if natLeBool 6 k' then
                      0x599399633b0a6454ed29c2f14fe840c402f2c997e3d1f13b196a656
                    else
                      0x2c30f959d72bd7e481a1460f5a8e526dd26dddeb707f2a74cfaa15f
                  else
                    if natLeBool 4 k' then
                      0x12e20781264a82988f2e279c5da1243c13deefc4b66aa5b62577cbf
                    else
                      0x62fba39dd2e3f9c59ecf41d8aa630fab46fbc3e6377eaa498235f4
                else
                  if natLeBool 1 k' then
                    if natLeBool 2 k' then
                      0x118ab9f9e53c321ad82da6c4d8b8d86b85b958f0d8f9ba9d584b37
                    else
                      0x79ffea0034ae5dabe38f2869074fcb204c35e0ea53ad30cd219a
                  else
                    0x3b83eba7c228e0c413277673a56e76e1d75bae68f5768cf076
            else 0
          else
            if natLeBool (k' + 1) 15 then
              if natLeBool 7 k' then
                if natLeBool 11 k' then
                  if natLeBool 13 k' then
                    if natLeBool 14 k' then
                      0x5b3a12b076f87d228a5fd6e1e5e8233305c86b68076bb719ad7b62
                    else
                      0x3d9cec37f92c13f9516c60e6f87d72e76369edd93bbaf108539ccf
                  else
                    if natLeBool 12 k' then
                      0x28f50ba809dad3721c8e987c7b4cc8aaa4a375ae021932227861a0
                    else
                      0x1ab807ecba9f3301befd8c4a5d47583a95d5854e4d2171e5e45594
                else
                  if natLeBool 9 k' then
                    if natLeBool 10 k' then
                      0x110a1fbddd60c0df85f16abb98aafe9ccef43a5cec769346516317
                    else
                      0xa915d81e39c5d565c9d0af5ad4ba6b7c78ef9f2879672bac9f921
                  else
                    if natLeBool 8 k' then
                      0x653d6b67a10567df28abf1a371ef75b15aaf8948a99572d88459d
                    else
                      0x39e5ccd8a00ddb4af76496cc4a6f86bbb13ba40d49a23ddca69b3
              else
                if natLeBool 3 k' then
                  if natLeBool 5 k' then
                    if natLeBool 6 k' then
                      0x1f19645cf4d1607287d40fa16fa51387a55f8cacc450cedc18dd6
                    else
                      0xf3f2c0106252d9581f0a1839b84cc0e336b11cefb6960bf119c6
                  else
                    if natLeBool 4 k' then
                      0x674d36a446ac64dea69c090d7f58a72bc8425365007ab8cb1754
                    else
                      0x21547f17738895101df8a5449094d7fb91514ca1449cda3c0dd0
                else
                  if natLeBool 1 k' then
                    if natLeBool 2 k' then
                      0x5b89bc9b6518aeb5ced20f4ae831390a48279981e269708e632
                    else
                      0x27f5b1feb4b3f5169d4aed88fd4f4c8947c74be521ebe7d8c3
                  else
                    0x142e3f729dba99556754133f61ac15373decb6d36be14453
            else 0
        else
          if natLeBool (k' + 1) 15 then
            if natLeBool 7 k' then
              if natLeBool 11 k' then
                if natLeBool 13 k' then
                  if natLeBool 14 k' then
                    0x1e85a85edb6ef3f6266874490fda42df763b5d921cd0370835f1
                  else
                    0x14953bbd1870a95acf2e4f2b0771d33fbdfde11ddd895b756788
                else
                  if natLeBool 12 k' then
                    0xda9285fc28e50d04b2f0fa296de9e62c28d653f652e264d9201
                  else
                    0x8e597611bc7e97f6303b01c8f4084b2e0bc87f3fe33103c81f1
              else
                if natLeBool 9 k' then
                  if natLeBool 10 k' then
                    0x5a9ef56dc0aeb1dc91c1d359e9d87eba0c27a2265ec9ab79748
                  else
                    0x381906b0da0c1c55fa62c0a5661ad1e785c89f093ed0dac9f66
                else
                  if natLeBool 8 k' then
                    0x2185afda346db4baed7626c80fa9aab1ce50085c23b373e5561
                  else
                    0x132175ceb646da8cde715b618177b7d6b06940fab6b04e03972
            else
              if natLeBool 3 k' then
                if natLeBool 5 k' then
                  if natLeBool 6 k' then
                    0xa40c4d28a3a76bd25027dc166f3cc777eba23b9337fc2801d3
                  else
                    0x503c8f867515e2bceca40eae93e581b01aaa1dbf53422f3569
                else
                  if natLeBool 4 k' then
                    0x21e49202571c2e15fff3807bcc1b5fa48d7cce0f942f929bc1
                  else
                    0xae9047985a0b833cf8a1d82f5a76e2f09722acd090829d1b6
              else
                if natLeBool 1 k' then
                  if natLeBool 2 k' then
                    0x1df1f6c409c3ea3994a475da54bc7c943f91a52ad9992337f
                  else
                    0xd14ee2eb6886d73437d82b3586e8fe0b95147fa6b1546f3
                else
                  0x69a70ad484450b742635edb57c83214d9140e80bb96eb
          else 0
    else
      if natLeBool 3 b then
        if natLeBool 4 b then
          if natLeBool 5 b then
            if natLeBool (k' + 1) 15 then
              if natLeBool 7 k' then
                if natLeBool 11 k' then
                  if natLeBool 13 k' then
                    if natLeBool 14 k' then
                      0x9ff2598193a541e682676fcb47c6f8ae0c214f0541d6361ee
                    else
                      0x6bd95d0be361f0cb626049c23b84628ef94114ef8607d171c
                  else
                    if natLeBool 12 k' then
                      0x47920904515de4ebe182c4f928a9490360caf890f48c00683
                    else
                      0x2e9b3c55d172f5e5f026cb8e1e1aebf46b1a8424af93a176f
                else
                  if natLeBool 9 k' then
                    if natLeBool 10 k' then
                      0x1daab56d9f2c2425d9d3c7a727eeac9a52c4121e3ee77b63e
                    else
                      0x125cecad302af825199e1de412ed56d9b8db24599aa5f13e8
                  else
                    if natLeBool 8 k' then
                      0xaf8d9226924b4d80a61309c45caebbd9b84e929aed0ca6d2
                    else
                      0x642d488a6a7962b151585e09ff399bfb400cde01364b233f
              else
                if natLeBool 3 k' then
                  if natLeBool 5 k' then
                    if natLeBool 6 k' then
                      0x35af5aeea239b840fc6ee533de28023823d1a7fe75177473
                    else
                      0x1a417aa915ea1de3e50a02cb4ee44e3cf97274c0aafe6f23
                  else
                    if natLeBool 4 k' then
                      0xb1719983094aa30f47ba2147870fdc38f9566be596cf1f8
                    else
                      0x391e9f37fb976f1f88118d2dc9403dcd9140bb12ff89a3f
                else
                  if natLeBool 1 k' then
                    if natLeBool 2 k' then
                      0x9cca95b9905cad5a8ab0db3c942cfc9fe0e709a363ef10
                    else
                      0x447f0a4d4e7cb4164aba6dad7692a226b96a7cddec992
                  else
                    0x229364cbee00cd806732029a93dbf91569ca8e0b5bb
            else 0
          else
            if natLeBool (k' + 1) 15 then
              if natLeBool 7 k' then
                if natLeBool 11 k' then
                  if natLeBool 13 k' then
                    if natLeBool 14 k' then
                      0x3456b902e664376aa7c51b003d5f087d6d89f4bbd513b67
                    else
                      0x234a944d0c07d553089aaac79c9bfb5fdbfb9b997f99f4a
                  else
                    if natLeBool 12 k' then
                      0x176b8c53b7b39649e38bef050d35d3c0b0f7a0e94f3c14b
                    else
                      0xf405015e69f07329d215d4f50956f5aa97c3c9ba20696f
                else
                  if natLeBool 9 k' then
                    if natLeBool 10 k' then
                      0x9b546d0be0dace6cb19bb971bf9b897f174fb000544787
                    else
                      0x602569827c71e6dd6e9a86fb72962466578f81e4b47520
                  else
                    if natLeBool 8 k' then
                      0x3972f1743b2be0f32e6ca59a24c4fd6df948eae4ad0bbb
                    else
                      0x20c8700c1ae5a401d803015b8be8afc8ddff84edd09501
              else
                if natLeBool 3 k' then
                  if natLeBool 5 k' then
                    if natLeBool 6 k' then
                      0x11919a2a32259edd1d17b9e7c8c3656c767a608d768c80
                    else
                      0x897b20ccf86280ce2defdd8aefcf4206c8721234f9c86
                  else
                    if natLeBool 4 k' then
                      0x3a1294656b8aee53bbadafd9da3e09c024c1d9c3b395b
                    else
                      0x12b1cd4213436c3edde054199fe533b7d4e8a765704de
                else
                  if natLeBool 1 k' then
                    if natLeBool 2 k' then
                      0x3351deadc96ae0c9634b288b8a9d172bdb86ab68cfc2
                    else
                      0x166b1d7cb0cd67178e162dd52bcbe8fe6c148643a76
                  else
                    0xb5099253f24864f8d2848b39b912b2aa3dfb9350
            else 0
        else
          if natLeBool (k' + 1) 15 then
            if natLeBool 7 k' then
              if natLeBool 11 k' then
                if natLeBool 13 k' then
                  if natLeBool 14 k' then
                    0x1121492027c3fe71f2881749277b863c33ea77fea35ca
                  else
                    0xb8d30c6390c09c75c3766fded5fefd95c3f59ddb9d94
                else
                  if natLeBool 12 k' then
                    0x7aaa2161dd89eb2bbfa90a4ccda64f8475c749666ddb
                  else
                    0x4fe313aa7c24ae603c098dafb2de4dd2ed1edc1dfa00
              else
                if natLeBool 9 k' then
                  if natLeBool 10 k' then
                    0x32db65983922e1cfc708d0d10078faec17dff81a712b
                  else
                    0x1f7ba92b9d7183d40fb09b00b2588d6015c12edeac97
                else
                  if natLeBool 8 k' then
                    0x12d064ad49f0b00721f8a9b18556ab35259fe313b59c
                  else
                    0xabcd8bf109b1023c40188825e8ef2411e4a9387ff13
            else
              if natLeBool 3 k' then
                if natLeBool 5 k' then
                  if natLeBool 6 k' then
                    0x5c164d018c250347cfe1fda4f72761351631de80929
                  else
                    0x2d0c4f8d556d0289acc95269f049163a6195dc723ee
                else
                  if natLeBool 4 k' then
                    0x1308d5e3bb2719b023ea09b55f93880aaceab2a92bb
                  else
                    0x6217668701fe2f465f278c3f8a34051b62f8c811d4
              else
                if natLeBool 1 k' then
                  if natLeBool 2 k' then
                    0x10d8f39e6daed733d3fff7cf5c3527aba696f89505
                  else
                    0x75a77d2fdb384f7e18ecb63c89662218381af7db
                else
                  0x3b41055ed4e698b3e2565edca7830de200d77a
          else 0
      else
        if natLeBool 1 b then
          if natLeBool 2 b then
            if natLeBool (k' + 1) 15 then
              if natLeBool 7 k' then
                if natLeBool 11 k' then
                  if natLeBool 13 k' then
                    if natLeBool 14 k' then
                      0x59e60482fd45ec1f34cbef99bee39fe99e676be2af
                    else
                      0x3ca172069fd16518713f639cbb032a31388cbfaace
                  else
                    if natLeBool 12 k' then
                      0x283ec0350f90950958e76256e245bd92661fac7abc
                    else
                      0x1a36cf62c536b34b96581a0f1340861052930c2b32
                else
                  if natLeBool 9 k' then
                    if natLeBool 10 k' then
                      0x10b0dbe99cd2e47b13e538d499e25443ab94a9fc53
                    else
                      0xa559113469a271318c1b87a873d7e714e32d6704b
                  else
                    if natLeBool 8 k' then
                      0x62d44328704d8266cd121d30bbcf0940cf1572654
                    else
                      0x386a8edb1e7dd02c3de6b6e325da33a4bfb573c27
              else
                if natLeBool 3 k' then
                  if natLeBool 5 k' then
                    if natLeBool 6 k' then
                      0x1e3f2102be4eb8735206fd916615238d50bc43494
                    else
                      0xeccf3d8bb6a3e26ae615d88f4ed566e750c2dcc7
                  else
                    if natLeBool 4 k' then
                      0x64195a77452cf539ca2f7c63e7ad822ebe93cb9a
                    else
                      0x204235c5bbd79c78d7eaffea9b17bf75066ba8ad
                else
                  if natLeBool 1 k' then
                    if natLeBool 2 k' then
                      0x58bce16638c4c1a736f72a8d52947c5be945da9
                    else
                      0x26b5290d1442741e933733d9bd4499d485b3b0
                  else
                    0x1371732a28b8502bd3a2e822a1e27f200330
            else 0
          else
            if natLeBool (k' + 1) 15 then
              if natLeBool 7 k' then
                if natLeBool 11 k' then
                  if natLeBool 13 k' then
                    if natLeBool 14 k' then
                      0x1dc8cdaf7b29e61aa07445dc5f3c73a0289158e4
                    else
                      0x140fb0d2d37b0385e63364f5c19481ad8c21e044
                  else
                    if natLeBool 12 k' then
                      0xd4cc7d3eff570405757c1a7296cd46619e95f33
                    else
                      0x8a747ac2370ec0da1b32823040e223e068e078d
                else
                  if natLeBool 9 k' then
                    if natLeBool 10 k' then
                      0x5812228de3482bb1626f1f06d67e69c4b1be069
                    else
                      0x367cb73140c2ac4cdd55d7f70e1b7217cec7e55
                  else
                    if natLeBool 8 k' then
                      0x208ce24768b29b36fb5472dda8cd5ff5892898e
                    else
                      0x12941d8a3128c8fbcb08ecef01c7ca589fa40f0
              else
                if natLeBool 3 k' then
                  if natLeBool 5 k' then
                    if natLeBool 6 k' then
                      0x9f7059e41af482cc2d53fe49bd51a50ce9ed33
                    else
                      0x4e20e1afc73e3342df4614c1c674c4ac6c5aa9
                  else
                    if natLeBool 4 k' then
                      0x2121cec9bd432b00619d73729c91db98dad796
                    else
                      0xac05d67d61ded01b78c306f3ea8a3d3018c84
                else
                  if natLeBool 1 k' then
                    if natLeBool 2 k' then
                      0x1de68da66e886aefa203b2c04006e89162857
                    else
                      0x847ccdfcb0e219422c33b4358b57253cd2d
                  else
                    0x0
            else 0
        else
          if natLeBool (k' + 1) 15 then
            if natLeBool 7 k' then
              if natLeBool 11 k' then
                if natLeBool 13 k' then
                  if natLeBool 14 k' then
                    0x9cb9b3e9ef88dc235417cfb28a1dc94d2076b
                  else
                    0x690e5f2cff6cde65aaf2719ad2f3542fa1310
                else
                  if natLeBool 12 k' then
                    0x4545902b3c6364f97224f34fffdcdef43a077
                  else
                    0x2ccaa08b35e593831ba255a7c769d3aca812d
              else
                if natLeBool 9 k' then
                  if natLeBool 10 k' then
                    0x1c4925864ab91f040a6c18140a2d1f6b9e1b3
                  else
                    0x115947a3b97eb9ac4294ce8a77fdae1c30aeb
                else
                  if natLeBool 8 k' then
                    0xa412c7160da795c9c317352840441e866523
                  else
                    0x5c64e0502b3bf8c82a38595853d7e1a55663
            else
              if natLeBool 3 k' then
                if natLeBool 5 k' then
                  if natLeBool 6 k' then
                    0x30ad7871a63a156b930d9a05166ca781f1b0
                  else
                    0x1741001370b1eb0fd0d1ba3c1397fdeda61d
                else
                  if natLeBool 4 k' then
                    0x97942e9b119cbe2cb2d69178b1658867577
                  else
                    0x2d9da337fade1f2c1d3bf9c6edb9c0b8cb2
              else
                if natLeBool 1 k' then
                  if natLeBool 2 k' then
                    0x68875a277c705f8a74632ca97081580f67
                  else
                    0x12f0c28c3dc66131341c1996ec960bfa2
                else
                  0x0
          else 0
  else 0

theorem seed_ok_14_32 :
    ((List.range (14 + 1)).all fun k' =>
      natLeBool (Uniform2754.ChainGuard.seed k' (14 - k')) (valT_14_32 11 k')) = true := by
  decide +kernel

theorem blk0_ok_14_32 :
    checkBlockStep fullLow 14 32 0 (valT_14_32 0) (valT_14_32 1) = true := by
  decide +kernel

theorem blk1_ok_14_32 :
    checkBlockStep fullLow 14 32 1 (valT_14_32 1) (valT_14_32 2) = true := by
  decide +kernel

theorem blk2_ok_14_32 :
    checkBlockStep fullLow 14 32 2 (valT_14_32 2) (valT_14_32 3) = true := by
  decide +kernel

theorem blk3_ok_14_32 :
    checkBlockStep fullLow 14 32 3 (valT_14_32 3) (valT_14_32 4) = true := by
  decide +kernel

theorem blk4_ok_14_32 :
    checkBlockStep fullLow 14 32 4 (valT_14_32 4) (valT_14_32 5) = true := by
  decide +kernel

theorem blk5_ok_14_32 :
    checkBlockStep fullLow 14 32 5 (valT_14_32 5) (valT_14_32 6) = true := by
  decide +kernel

theorem blk6_ok_14_32 :
    checkBlockStep fullLow 14 32 6 (valT_14_32 6) (valT_14_32 7) = true := by
  decide +kernel

theorem blk7_ok_14_32 :
    checkBlockStep fullLow 14 32 7 (valT_14_32 7) (valT_14_32 8) = true := by
  decide +kernel

theorem blk8_ok_14_32 :
    checkBlockStep fullLow 14 32 8 (valT_14_32 8) (valT_14_32 9) = true := by
  decide +kernel

theorem blk9_ok_14_32 :
    checkBlockStep fullLow 14 32 9 (valT_14_32 9) (valT_14_32 10) = true := by
  decide +kernel

theorem blk10_ok_14_32 :
    checkBlockStep fullLow 14 32 10 (valT_14_32 10) (valT_14_32 11) = true := by
  decide +kernel

theorem blk_all_ok_14_32 (b : ℕ) (hb : b < 11) :
    checkBlockStep fullLow 14 32 b (valT_14_32 b) (valT_14_32 (b + 1)) = true := by
  interval_cases b
  · exact blk0_ok_14_32
  · exact blk1_ok_14_32
  · exact blk2_ok_14_32
  · exact blk3_ok_14_32
  · exact blk4_ok_14_32
  · exact blk5_ok_14_32
  · exact blk6_ok_14_32
  · exact blk7_ok_14_32
  · exact blk8_ok_14_32
  · exact blk9_ok_14_32
  · exact blk10_ok_14_32

theorem root_ok_14_32 :
    ((List.range (14 + 1)).all fun k' =>
      if natLeBool 9 k' then natLeBool (valT_14_32 0 k') (Cell14_32.scalar0_14_32 k') else true) = true := by
  decide +kernel

theorem rad_ok_14_32 :
    checkCellRadii fullLow 14 32 valT_14_32 Cell14_32.rad14_32 = true := by
  decide +kernel

/-- Complete backward scalar certificate for Product cell `(14, 32)`. -/
theorem cellScalar_ok_14_32 :
    checkCellScalar fullLow 14 32 valT_14_32 Cell14_32.scalar0_14_32 Cell14_32.rad14_32 = true :=
  cellScalar_of_parts seed_ok_14_32 blk_all_ok_14_32 root_ok_14_32 rad_ok_14_32

noncomputable section

/-- Full-degree `Spill.Radius` (`cut = 28`) against `Cell14_32.rad14_32` for Product cell `(14, 32)`. -/
theorem fullRadius_14_32 {b : ℕ} (hb : b < 11)
    (s : Fin 14 → Reentry.Paired.ChainHistory.Kind)
    (hk8 : Uniform2754.Small.size s .center ≤ 8) :
    Reentry.ChainBins.Spill.Radius 32 b s (111 / 100)
      (fun i => (valT_14_32 (b + 1) i : ℚ) / (2 ^ 244 : ℚ))
      (fun m => (Cell14_32.rad14_32 b (Uniform2754.Small.size s .center) m : ℚ) / (2 ^ 244 : ℚ)) 28 :=
  fullRadius_of_cellScalar fullLow_template_le (by norm_num : 14 ≤ 28)
    cellScalar_ok_14_32 hb s hk8

/-- Status-(a) `ScalarRootBound` for Product cell `(14, 32)` (`k = 1`, `i = 13`). -/
theorem scalarRootBound_14_32 :
    CellCommon.ScalarRootBound (1 : Fin 3)
      (fun j : Fin 14 => nuLawProd (1 : Fin 3) 14 (j.val + 1))
      (fun _ => Reentry.ZProd (1 : Fin 3) 14)
      Cell14_32.L14_32 :=
  scalarRootBound_of_cellScalar (k := (1 : Fin 3)) (Or.inr rfl)
    (by norm_num : 14 ≤ 28) Cell14_32.V14_32 fullLow_template_le
    (cellScalar_ok_14_32 :
      checkCellScalar fullLow 14 (Event.width (1 : Fin 3))
        valT_14_32 Cell14_32.scalar0_14_32 Cell14_32.rad14_32 = true)

end

#print axioms seed_ok_14_32
#print axioms blk0_ok_14_32
#print axioms blk1_ok_14_32
#print axioms blk2_ok_14_32
#print axioms blk3_ok_14_32
#print axioms blk4_ok_14_32
#print axioms blk5_ok_14_32
#print axioms blk6_ok_14_32
#print axioms blk7_ok_14_32
#print axioms blk8_ok_14_32
#print axioms blk9_ok_14_32
#print axioms blk10_ok_14_32
#print axioms blk_all_ok_14_32
#print axioms root_ok_14_32
#print axioms rad_ok_14_32
#print axioms cellScalar_ok_14_32
#print axioms fullRadius_14_32
#print axioms scalarRootBound_14_32
end Uniform2754.ChainDetailed.Product
