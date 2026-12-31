import ProductCuts2752
import Uniform2752FinalPProductFullLowV2
import Uniform2752FinalPProductCell14_16Defs

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

namespace Uniform2754.ChainDetailed.Product

set_option Elab.async false
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29

/-- 244-bit backward scalar continuation table `T_b(k')` for cell `14_16`. -/
def valT_14_16 (b k' : ℕ) : ℕ :=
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
                      0x234aa1a572cb01014674e707b7d1a776812dad96773fc12
                  else
                    if natLeBool 12 k' then
                      0x176b9e859a3acc9fd615f0ede097ca04a7a0177633b6600
                    else
                      0xf406269b801b7b442f9d98059204113640bae7dcb6a36d
                else
                  if natLeBool 9 k' then
                    if natLeBool 10 k' then
                      0x9b556eedec1217d451c4dc7aa1c57aeea4a09db04634dc
                    else
                      0x60263986d461f13bdd72935082ccfad7211c790f2a48c4
                  else
                    if natLeBool 8 k' then
                      0x39738e33086e4c00fb367069ad85c04cb0ca2189e60329
                    else
                      0x20c8dee8d9fbdd13980680f7cae5003c7f864177e75b0b
              else
                if natLeBool 3 k' then
                  if natLeBool 5 k' then
                    if natLeBool 6 k' then
                      0x1191e36ae49de83958117a9bcfaf4446259d568389461f
                    else
                      0x897de8caea0b1ddf86cb1da5eb2320a6cfc498992030b
                  else
                    if natLeBool 4 k' then
                      0x3a14156dea8d527070252525f0ebabc285dd988c46da7
                    else
                      0x12b27655da92245544daa1668f393c1ccfff10723407f
                else
                  if natLeBool 1 k' then
                    if natLeBool 2 k' then
                      0x3354aa82e97b5396820848ae73488069e406654f64cf
                    else
                      0x166bfe245bcd7ef735b46c56b9d28a40e8c1785c5c5
                  else
                    0xb5099253f24864f8d2848b39b912b2aa3dfb9350
            else 0
        else
          if natLeBool (k' + 1) 15 then
            if natLeBool 7 k' then
              if natLeBool 11 k' then
                if natLeBool 13 k' then
                  if natLeBool 14 k' then
                    0x1121f2b6a85192dc1f6e00a05a04234a867d50a59ee17
                  else
                    0xb8deb9b7a4803f629a841345bf3189f15dd2b950a697
                else
                  if natLeBool 12 k' then
                    0x7ab50c9025ba5492b0fbbea058a7929e4d584c2afb97
                  else
                    0x4fec628641d6627550b6df74f3d31c3164151d1b20a5
              else
                if natLeBool 9 k' then
                  if natLeBool 10 k' then
                    0x32e2d4960d1d6782e47dcc76ba804034ea20c91ee169
                  else
                    0x1f8149154629afab14d5542649da8af686aea0ebfba4
                else
                  if natLeBool 8 k' then
                    0x12d4705baeccc7933d460bc54316e77c444d0723a01f
                  else
                    0xabf9b19f53fb13221eb8fb3f21c33dff1849a162774
            else
              if natLeBool 3 k' then
                if natLeBool 5 k' then
                  if natLeBool 6 k' then
                    0x5c3299ea4cdbdbb711143d4a9954f76be9c9723f117
                  else
                    0x2d1d0bc1cdbc99860d2666c5046631f76d84dae7dce
                else
                  if natLeBool 4 k' then
                    0x1311a6b2081e70dac350199f722a342e9e3a52ba353
                  else
                    0x6253a9b8b580c8fd52e0b035876c7412d81ea21e1e
              else
                if natLeBool 1 k' then
                  if natLeBool 2 k' then
                    0x10e86d76ae4ca7d70da82514ae96ee0eade95f2210
                  else
                    0x760170aa9804f70b32b36ce08b0343a7eaab1261
                else
                  0x3b43c0b7b60d474e6583946d5617ebdb0439c3
          else 0
      else
        if natLeBool 1 b then
          if natLeBool 2 b then
            if natLeBool (k' + 1) 15 then
              if natLeBool 7 k' then
                if natLeBool 11 k' then
                  if natLeBool 13 k' then
                    if natLeBool 14 k' then
                      0x5a222b8e04a25c37c94a8899b31715494d6bc9720b
                    else
                      0x3ccdc0099e9fe0d072d33ea8906b780b809803385e
                  else
                    if natLeBool 12 k' then
                      0x285ec4ff2130d860e4bfb9c0980bc2f77105252310
                    else
                      0x1a4d785e0c4461960ab3b9eb83e5435ab6c794bfa2
                else
                  if natLeBool 9 k' then
                    if natLeBool 10 k' then
                      0x10c084cc3e79cfa38275fa2a133f8790a96809b398
                    else
                      0xa6017538d1e9f740ddeae9b3db9190ce93ebc42f7
                  else
                    if natLeBool 8 k' then
                      0x6341ac9d402fec6284f4d4004f16f4951182d3176
                    else
                      0x38aeafb7a97c44cf7ea000eed90d0fab5180e9718
              else
                if natLeBool 3 k' then
                  if natLeBool 5 k' then
                    if natLeBool 6 k' then
                      0x1e6739b119989aee5f96a9a50c8c5a58cb2ba2216
                    else
                      0xee2bd219aac59ae8874ce927a20534bc310c9d66
                  else
                    if natLeBool 4 k' then
                      0x64c0c202ceb92d7b8d5215049f786b4a27f7c271
                    else
                      0x208255a5dd2ee077f91528f3a259c4d3cacd9267
                else
                  if natLeBool 1 k' then
                    if natLeBool 2 k' then
                      0x59a27761dece75f38fb09ec7fe89b5661e07637
                    else
                      0x270e6b59f205588245fd614efba5cda717129e
                  else
                    0x138194bcea097f53cb4cf08b48a32d9ecc3c
            else 0
          else
            if natLeBool (k' + 1) 15 then
              if natLeBool 7 k' then
                if natLeBool 11 k' then
                  if natLeBool 13 k' then
                    if natLeBool 14 k' then
                      0x1e0713679e5b71f0ff3d2e45a623653885f55569
                    else
                      0x14331b84dcae35b78ce02b591c906f7c37afb6da
                  else
                    if natLeBool 12 k' then
                      0xd5fabd48b3d65da78017f21d992be32702d963c
                    else
                      0x8b05d5918d6a5427ed952708a88f07807d0eac6
                else
                  if natLeBool 9 k' then
                    if natLeBool 10 k' then
                      0x584b03523f42d1495695c2f7c6c2054f79474bd
                    else
                      0x36876e0e1a3eceea3972c40cb3b447001f59001
                  else
                    if natLeBool 8 k' then
                      0x20829dee82ca560a191d402212be494df19edf9
                    else
                      0x12830bd265e24e209375deed605beba8e5f4a89
              else
                if natLeBool 3 k' then
                  if natLeBool 5 k' then
                    if natLeBool 6 k' then
                      0x9e6744d0c38f766a8e4ef14d98695aea04cb52
                    else
                      0x4d5267dee4612ba4bfb660687397e54130fdc2
                  else
                    if natLeBool 4 k' then
                      0x209a857afbcd5aa12605c3ffd57a4f51ef8b7d
                    else
                      0xa7860608dcfc6635a4a99bab3edea02a0abdb
                else
                  if natLeBool 1 k' then
                    if natLeBool 2 k' then
                      0x1c3e98ea18800b2efae2a2524f96db28c7cc0
                    else
                      0x568a5b6276355320b53bb9cf6c12c1b9ba7
                  else
                    0x0
            else 0
        else
          if natLeBool (k' + 1) 15 then
            if natLeBool 7 k' then
              if natLeBool 11 k' then
                if natLeBool 13 k' then
                  if natLeBool 14 k' then
                    0x96dd3bc97510d5a178cdedea12e5db792cee4
                  else
                    0x64eafa06e40e54bf46edbc754ac1de9ad3081
                else
                  if natLeBool 12 k' then
                    0x4263513757a68f28fc32a8a45b826357560f0
                  else
                    0x2ad018f272b923c04e26e05b41511f72a2cf8
              else
                if natLeBool 9 k' then
                  if natLeBool 10 k' then
                    0x1af409adfb31557721af55e5c2d2abee67227
                  else
                    0x1078c836a65c5f2722fae90b4d8df1aa8b9c8
                else
                  if natLeBool 8 k' then
                    0x9b1a1b74ae683eba32761f7d5b1f41d5eb4e
                  else
                    0x56de94350b1879599e756de1329a48c3a70f
            else
              if natLeBool 3 k' then
                if natLeBool 5 k' then
                  if natLeBool 6 k' then
                    0x2d71eb03a003f6b21a7755964bca76c6a586
                  else
                    0x157f4b589746130c6bbe524b130f62c46264
                else
                  if natLeBool 4 k' then
                    0x8a007ad261261cda31666759b678c258735
                  else
                    0x28570e74fb1cbf2b7c3df0c3aedf1e4e6b3
              else
                if natLeBool 1 k' then
                  if natLeBool 2 k' then
                    0x54f264e8495c8cdf8d7f7b3400b8d1f275
                  else
                    0xc5f321b6c2146c6daa37511eac80e6f8
                else
                  0x0
          else 0
  else 0

theorem seed_ok_14_16 :
    ((List.range (14 + 1)).all fun k' =>
      natLeBool (Uniform2754.ChainGuard.seed k' (14 - k')) (valT_14_16 11 k')) = true := by
  decide +kernel

theorem blk0_ok_14_16 :
    checkBlockStep fullLow 14 16 0 (valT_14_16 0) (valT_14_16 1) = true := by
  decide +kernel

theorem blk1_ok_14_16 :
    checkBlockStep fullLow 14 16 1 (valT_14_16 1) (valT_14_16 2) = true := by
  decide +kernel

theorem blk2_ok_14_16 :
    checkBlockStep fullLow 14 16 2 (valT_14_16 2) (valT_14_16 3) = true := by
  decide +kernel

theorem blk3_ok_14_16 :
    checkBlockStep fullLow 14 16 3 (valT_14_16 3) (valT_14_16 4) = true := by
  decide +kernel

theorem blk4_ok_14_16 :
    checkBlockStep fullLow 14 16 4 (valT_14_16 4) (valT_14_16 5) = true := by
  decide +kernel

theorem blk5_ok_14_16 :
    checkBlockStep fullLow 14 16 5 (valT_14_16 5) (valT_14_16 6) = true := by
  decide +kernel

theorem blk6_ok_14_16 :
    checkBlockStep fullLow 14 16 6 (valT_14_16 6) (valT_14_16 7) = true := by
  decide +kernel

theorem blk7_ok_14_16 :
    checkBlockStep fullLow 14 16 7 (valT_14_16 7) (valT_14_16 8) = true := by
  decide +kernel

theorem blk8_ok_14_16 :
    checkBlockStep fullLow 14 16 8 (valT_14_16 8) (valT_14_16 9) = true := by
  decide +kernel

theorem blk9_ok_14_16 :
    checkBlockStep fullLow 14 16 9 (valT_14_16 9) (valT_14_16 10) = true := by
  decide +kernel

theorem blk10_ok_14_16 :
    checkBlockStep fullLow 14 16 10 (valT_14_16 10) (valT_14_16 11) = true := by
  decide +kernel

theorem blk_all_ok_14_16 (b : ℕ) (hb : b < 11) :
    checkBlockStep fullLow 14 16 b (valT_14_16 b) (valT_14_16 (b + 1)) = true := by
  interval_cases b
  · exact blk0_ok_14_16
  · exact blk1_ok_14_16
  · exact blk2_ok_14_16
  · exact blk3_ok_14_16
  · exact blk4_ok_14_16
  · exact blk5_ok_14_16
  · exact blk6_ok_14_16
  · exact blk7_ok_14_16
  · exact blk8_ok_14_16
  · exact blk9_ok_14_16
  · exact blk10_ok_14_16

theorem root_ok_14_16 :
    ((List.range (14 + 1)).all fun k' =>
      if natLeBool 9 k' then natLeBool (valT_14_16 0 k') (Cell14_16.scalar0_14_16 k') else true) = true := by
  decide +kernel

theorem rad_ok_14_16 :
    checkCellRadii fullLow 14 16 valT_14_16 Cell14_16.rad14_16 = true := by
  decide +kernel

/-- Complete backward scalar certificate for Product cell `(14, 16)`. -/
theorem cellScalar_ok_14_16 :
    checkCellScalar fullLow 14 16 valT_14_16 Cell14_16.scalar0_14_16 Cell14_16.rad14_16 = true :=
  cellScalar_of_parts seed_ok_14_16 blk_all_ok_14_16 root_ok_14_16 rad_ok_14_16

noncomputable section

/-- Full-degree `Spill.Radius` (`cut = 28`) against `Cell14_16.rad14_16` for Product cell `(14, 16)`. -/
theorem fullRadius_14_16 {b : ℕ} (hb : b < 11)
    (s : Fin 14 → Reentry.Paired.ChainHistory.Kind)
    (hk8 : Uniform2754.Small.size s .center ≤ 8) :
    Reentry.ChainBins.Spill.Radius 16 b s (111 / 100)
      (fun i => (valT_14_16 (b + 1) i : ℚ) / (2 ^ 244 : ℚ))
      (fun m => (Cell14_16.rad14_16 b (Uniform2754.Small.size s .center) m : ℚ) / (2 ^ 244 : ℚ)) 28 :=
  fullRadius_of_cellScalar fullLow_template_le (by norm_num : 14 ≤ 28)
    cellScalar_ok_14_16 hb s hk8

/-- Status-(a) `ScalarRootBound` for Product cell `(14, 16)` (`k = 0`, `i = 13`). -/
theorem scalarRootBound_14_16 :
    CellCommon.ScalarRootBound (0 : Fin 3)
      (fun j : Fin 14 => nuLawProd (0 : Fin 3) 14 (j.val + 1))
      (fun _ => Reentry.ZProd (0 : Fin 3) 14)
      Cell14_16.L14_16 :=
  scalarRootBound_of_cellScalar (k := (0 : Fin 3)) (Or.inl rfl)
    (by norm_num : 14 ≤ 28) Cell14_16.V14_16 fullLow_template_le
    (cellScalar_ok_14_16 :
      checkCellScalar fullLow 14 (Event.width (0 : Fin 3))
        valT_14_16 Cell14_16.scalar0_14_16 Cell14_16.rad14_16 = true)

end

#print axioms seed_ok_14_16
#print axioms blk0_ok_14_16
#print axioms blk1_ok_14_16
#print axioms blk2_ok_14_16
#print axioms blk3_ok_14_16
#print axioms blk4_ok_14_16
#print axioms blk5_ok_14_16
#print axioms blk6_ok_14_16
#print axioms blk7_ok_14_16
#print axioms blk8_ok_14_16
#print axioms blk9_ok_14_16
#print axioms blk10_ok_14_16
#print axioms blk_all_ok_14_16
#print axioms root_ok_14_16
#print axioms rad_ok_14_16
#print axioms cellScalar_ok_14_16
#print axioms fullRadius_14_16
#print axioms scalarRootBound_14_16
end Uniform2754.ChainDetailed.Product
