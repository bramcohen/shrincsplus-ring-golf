import ProductCuts2752
import Uniform2752FinalPProductFullLowV2
import Uniform2752FinalPProductCell16_16Defs

set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

namespace Uniform2754.ChainDetailed.Product

set_option Elab.async false
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29

/-- 244-bit backward scalar continuation table `T_b(k')` for cell `16_16`. -/
def valT_16_16 (b k' : ℕ) : ℕ :=
  if natLeBool (b + 1) 12 then
    if natLeBool 6 b then
      if natLeBool 9 b then
        if natLeBool 10 b then
          if natLeBool 11 b then
            if natLeBool (k' + 1) 17 then
              if natLeBool 8 k' then
                if natLeBool 12 k' then
                  if natLeBool 14 k' then
                    if natLeBool 15 k' then
                      if natLeBool 16 k' then
                        0x10000000000000000000000000000000000000000000000000000000000000
                      else
                        0x10000000000000000000000000000000000000000000000000000000000000
                    else
                      0x10000000000000000000000000000000000000000000000000000000000000
                  else
                    if natLeBool 13 k' then
                      0x10000000000000000000000000000000000000000000000000000000000000
                    else
                      0x10000000000000000000000000000000000000000000000000000000000000
                else
                  if natLeBool 10 k' then
                    if natLeBool 11 k' then
                      0x10000000000000000000000000000000000000000000000000000000000000
                    else
                      0x10000000000000000000000000000000000000000000000000000000000000
                  else
                    if natLeBool 9 k' then
                      0x10000000000000000000000000000000000000000000000000000000000000
                    else
                      0x10000000000000000000000000000000000000000000000000000000000000
              else
                if natLeBool 4 k' then
                  if natLeBool 6 k' then
                    if natLeBool 7 k' then
                      0x10000000000000000000000000000000000000000000000000000000000000
                    else
                      0x10000000000000000000000000000000000000000000000000000000000000
                  else
                    if natLeBool 5 k' then
                      0x10000000000000000000000000000000000000000000000000000000000000
                    else
                      0x10000000000000000000000000000000000000000000000000000000000000
                else
                  if natLeBool 2 k' then
                    if natLeBool 3 k' then
                      0x336c3e1a6394fe56ba683fd988ef96f9f3347c36e8042103c820b07d7c348
                    else
                      0x138769b41f5b45aca8fadf87ac24a12498d3c0081d9b4ca3634dcda28cf9b
                  else
                    if natLeBool 1 k' then
                      0xd3c80222aacbcb81240e974eedba709142516788fa9520b1563a0799381
                    else
                      0x72633b94c626da158a25e9c13e619215ba2888d5b801acff8b7b45fc41
            else 0
          else
            if natLeBool (k' + 1) 17 then
              if natLeBool 8 k' then
                if natLeBool 12 k' then
                  if natLeBool 14 k' then
                    if natLeBool 15 k' then
                      if natLeBool 16 k' then
                        0x94817ece94d9fbdd02f3296a9bb1639f9b942961b3f0956966c8f1a6bd922
                      else
                        0x68ec596109dde41f18ff6953d61ff427d8fe6160c6e7ab3d1f5d1524a1b1b
                    else
                      0x4958e65ae563d7caa769f5f28684b98d3fb9521d11bc03d59a6e6d6300716
                  else
                    if natLeBool 13 k' then
                      0x32a75a2b1f93b6d5bc9b82775547906dd29a4f3fb91957c20aef30e292eef
                    else
                      0x227dbbb6dbfd48e4394cab7b28196d1a5434f102efab1bc94019909dd40a3
                else
                  if natLeBool 10 k' then
                    if natLeBool 11 k' then
                      0x17192815a338b06c39a799849e23589aeb0ad2d866e49991d62464e84a50a
                    else
                      0xf29addcc5de26219d131450f0a851d799105052c4c0b70bd02919805ecad
                  else
                    if natLeBool 9 k' then
                      0x9b66f30ee36b318c79c7dab1bd7f4b52b3c68a833295476c5100a2ed7b57
                    else
                      0x6083788c4a37863e0a083e544210ba7da33967b1cc6c9f377abe424ec36e
              else
                if natLeBool 4 k' then
                  if natLeBool 6 k' then
                    if natLeBool 7 k' then
                      0x399160ffaa4cef1fe7f6838ba76c558d877fca775f9ce1027b170f95afdc
                    else
                      0x207dd6b46ce7ce2e649e72ab58dc3fd8244315e99b1d8bcf18bfca949142
                  else
                    if natLeBool 5 k' then
                      0x10ea9ebaf85d83e2b121787c75aafc93b49306dec9732c07b7ffc85030e7
                    else
                      0x7bc55aac3b63bf4546f5f1d07d8b4a4ea18171cb323c467ac15b091b38c
                else
                  if natLeBool 2 k' then
                    if natLeBool 3 k' then
                      0x2c709708d87fb7e69676a42ad51cb0c116a1ac5a96dca683b298cae7d17
                    else
                      0x9019be67dbb11724d20196402a2da381fc3e405503d7a7da0e212d8a48
                  else
                    if natLeBool 1 k' then
                      0x4c51c8126e63e0af72b48b1104411c2b8ddbc2e546175f8cb4733c58b
                    else
                      0x26b1ca3226184764c9f5b981b5c0179ffa1403046f9a691f1262837
            else 0
        else
          if natLeBool (k' + 1) 17 then
            if natLeBool 8 k' then
              if natLeBool 12 k' then
                if natLeBool 14 k' then
                  if natLeBool 15 k' then
                    if natLeBool 16 k' then
                      0x58dcbee1d35e0c09f3f8500f9a5e67f5630bab12188b16f3ee0b6333ef0
                    else
                      0x3e108203e7c30d64106834de980acbefe4831088a7ac7f2a595cb136c25
                  else
                    0x2adc43a5bea45c8cb3f65a9c48d18417bf86aa6a0968e2d098d7bf35882
                else
                  if natLeBool 13 k' then
                    0x1d36c6bf3ec047786ce7d0eb08750fdf4039d374020a37e9b736441c75f
                  else
                    0x139c3ac22c39bb67d4b6e3b4d3036d343d5e5ae8562a74d2b05089780e0
              else
                if natLeBool 10 k' then
                  if natLeBool 11 k' then
                    0xced5a93ebcfd16d9fbb3e1eaa3dace67cb4256d258f47f73fc3aa3f7aa
                  else
                    0x856658f0c18057c7a4074c2aece5d28028e6ff24ed6ddaf449c67e2e35
                else
                  if natLeBool 9 k' then
                    0x53c1eaafbf4d1802527870d079dc93c79988191cdf8afc83fab04b9498
                  else
                    0x32d68b2a4b5a8b92c951c953e61518af9cc7f9cffffb1872eb27018ac2
            else
              if natLeBool 4 k' then
                if natLeBool 6 k' then
                  if natLeBool 7 k' then
                    0x1d8697ca8065d0d957b460b8468676176ff451ebe7e0d4973aba624dbc
                  else
                    0x1025eb19a8bab22da40f1ebacc9036470485d1889f159d666219893108
                else
                  if natLeBool 5 k' then
                    0x8180e949fa78bdeaa57fb031724ba5020c6f4227c7ad27c16b8395224
                  else
                    0x3879d48892955e652d7f0e07a67ee9b7710c3969395c4ee8266dd19e8
              else
                if natLeBool 2 k' then
                  if natLeBool 3 k' then
                    0x130cb900116afac40edde4dd57ff3e37b2f0cdc04c2655f76779db07a
                  else
                    0x38b8fb3f224a79fefd0aab30490e9d8c05e6c136a34b811948a52757
                else
                  if natLeBool 1 k' then
                    0x19d5953c0c89b5021a35a3a34c00d2e841015546c4bbbb0a6fe3e88
                  else
                    0xedbb05bb96cd7abebc55b63be54826f85c7ab3c4f587c40239e6
          else 0
      else
        if natLeBool 7 b then
          if natLeBool 8 b then
            if natLeBool (k' + 1) 17 then
              if natLeBool 8 k' then
                if natLeBool 12 k' then
                  if natLeBool 14 k' then
                    if natLeBool 15 k' then
                      if natLeBool 16 k' then
                        0x25c0f6058d263d459bc1e57811f346ac3bc12bcb7605fbbaad01b2d07
                      else
                        0x1a3c26c31ec1d6ccbb893c3018f4c31f44077f5e2505dbad9eb4c4aba
                    else
                      0x1205897c45fe476e2291cd097307de3e4a57029e3e87d54968fd8cf54
                  else
                    if natLeBool 13 k' then
                      0xc373db2f05ffae2d6237cfdec19cb5e39687ac84fdc72dd2b907a6e6
                    else
                      0x82701932aa14e0ae26f2fc46b62f52375f4ac699ae656e1585c76263
                else
                  if natLeBool 10 k' then
                    if natLeBool 11 k' then
                      0x5575021cb66af29a0e3905c7edd6f6ea85f7c977663008e883fe905b
                    else
                      0x36c18a81e569ff3a4f27f3d553cae502a663d7a98af841ed07472c55
                  else
                    if natLeBool 9 k' then
                      0x22236584bdf75b51c4f520bbb409ffcc7981c5106c357e0ecbd16b4d
                    else
                      0x149013edd69e0a0215649f79aa19bde8bf828dedc781b273a7a5dcf5
              else
                if natLeBool 4 k' then
                  if natLeBool 6 k' then
                    if natLeBool 7 k' then
                      0xbd7866aedafab94783008b2ea85bf1b58cddbb1aae64cc304a24d7c
                    else
                      0x66a3267faa2a3b2c58bd971c85ffc60d483fc9fcd59ddee6a3f9060
                  else
                    if natLeBool 5 k' then
                      0x32ded05b9640cc6f9a755e9b30c80daee03b6324195e755284e81ff
                    else
                      0x15e05369b93b765148cc612db9a311cfe84b594350459c039f1b664
                else
                  if natLeBool 2 k' then
                    if natLeBool 3 k' then
                      0x73d5535ee6c585674630a8284a3d3f0f50a3a6c6f2681859ccd650
                    else
                      0x14f058b6209d478e8f9d04b269277be77cd8ed457e33178e731cfc
                  else
                    if natLeBool 1 k' then
                      0x98389f36151bd22f336d10219bfd10f6a24627c49ad18545a21b
                    else
                      0x573a63c3a90df46d3a0cd64c69c193f1500687e22cb96f5079
            else 0
          else
            if natLeBool (k' + 1) 17 then
              if natLeBool 8 k' then
                if natLeBool 12 k' then
                  if natLeBool 14 k' then
                    if natLeBool 15 k' then
                      if natLeBool 16 k' then
                        0xe414e438555749bcecf88a59906ca18531c78cda2b5ba6502a48d8
                      else
                        0x9e2e3572dde7bdfbea853a101edd4328e8e764c80f7baeafd44b94
                    else
                      0x6c6e83b34d9306b53726508a7894b42ca9121e6986d9500b2eeb2f
                  else
                    if natLeBool 13 k' then
                      0x4955cd42d67db135b067668636d02ff1c847224b65c6ec6a80c8dc
                    else
                      0x30d2e1ce14d5ede5f9a1603f9c1a88607be3bf14fc32110e894839
                else
                  if natLeBool 10 k' then
                    if natLeBool 11 k' then
                      0x1fe76d6fb2247877d483d5c9945b2078c9d54dd5cb715b9613fdee
                    else
                      0x1462573e2efaee2144d79588e209dad05d300147f9e74baf8a82f2
                  else
                    if natLeBool 9 k' then
                      0xcab2bdf2ec97e5389b3c24f8c5b3f54b804b178b53cdf3c55e46a
                    else
                      0x79a85bbd8a3460e5f03b40fb0be3f20c1db0fa7d6bd5eefc7505e
              else
                if natLeBool 4 k' then
                  if natLeBool 6 k' then
                    if natLeBool 7 k' then
                      0x45c56c1ca1aaeabc5d407f5ce90b1e6a0b84ff7e60050d37e6fd3
                    else
                      0x259b30e62a557517f6fa380dc9911e464a50ea1cb2537c6531e5e
                  else
                    if natLeBool 5 k' then
                      0x1284c83dbd2dc6f15bb7748f1c015e00ff09924e0e2a95e2e0397
                    else
                      0x7e40a731508c9710fe92f116c1fa36c110e6ae6b94a3fd657629
                else
                  if natLeBool 2 k' then
                    if natLeBool 3 k' then
                      0x2925d5b433d4eda8d83ef45bd2767fa9dc6327e4ac04030cb07c
                    else
                      0x736277dda1865b286528b2de0d45605ec19cf8473584f990fbf
                  else
                    if natLeBool 1 k' then
                      0x349895f8fbdc80974da9c8ce563a8767b1811a7045b9f7c5b6
                    else
                      0x1f31245146a07c92a3fe9fa5f2b88b6a85af0416dc2cab92
            else 0
        else
          if natLeBool (k' + 1) 17 then
            if natLeBool 8 k' then
              if natLeBool 12 k' then
                if natLeBool 14 k' then
                  if natLeBool 15 k' then
                    if natLeBool 16 k' then
                      0x50bc1b0d29114b306933836d966350563d45bffdb10c8b178163
                    else
                      0x37ea7a7b8bb14ae1022caabe88e3556a3f3e4e67f5ec5667dec8
                  else
                    0x264697680d88decec3c0d55ad9dc2bf3c571b1c82b2955cf0046
                else
                  if natLeBool 13 k' then
                    0x19d935beeaf02f3521a6bd9cb1ebb49d1f53c6712ecf66c11842
                  else
                    0x112ea06e5a3d145139df5b1742b9ef57cd4ef0746c0278476f85
              else
                if natLeBool 10 k' then
                  if natLeBool 11 k' then
                    0xb3596e3fba0fc4b3c8c445559c87c58ab04d865799d19684dc4
                  else
                    0x72647e9bc516abc743f33cb9cef3bdebbf1027b6d7b6defedb3
                else
                  if natLeBool 9 k' then
                    0x46f71322f055d64cee9d5564ee11fd1549d5d01446093156b26
                  else
                    0x2a82c5eb2a9eb4a4bbcac9a5795031a6ac0add202dbcc779c84
            else
              if natLeBool 4 k' then
                if natLeBool 6 k' then
                  if natLeBool 7 k' then
                    0x1854a0bb5028522e6847160582fc38f5bec5c19515beb597ead
                  else
                    0xd15f42ca3fd43f3e45ec4ee190c547e68ceee47c4baf6109e8
                else
                  if natLeBool 5 k' then
                    0x66ddf756d2a8a231ab295453a7475f48a10ff2200f544c7b99
                  else
                    0x2bba1c714346cad517bb69729c9fa0579597fcb894dfcf17ee
              else
                if natLeBool 2 k' then
                  if natLeBool 3 k' then
                    0xe382521986098b774546a0f61fc426684cc59cda4339e8048
                  else
                    0x27d78837e00b8ee251f1f269cdc1af52c2cb788a40c6117a4
                else
                  if natLeBool 1 k' then
                    0x122d4638b8b8be556618bb6d36e7add159bcc0fb402f0132
                  else
                    0xac5fc4cee08929b6357329de176a0a0290ff994f6ec4b
          else 0
    else
      if natLeBool 3 b then
        if natLeBool 4 b then
          if natLeBool 5 b then
            if natLeBool (k' + 1) 17 then
              if natLeBool 8 k' then
                if natLeBool 12 k' then
                  if natLeBool 14 k' then
                    if natLeBool 15 k' then
                      if natLeBool 16 k' then
                        0x1beb5ceb4e846acb79fda6c91684b99ba674d470306fc9bf3a
                      else
                        0x13559056fd3886d777ad2914750cda2966d27e48644f3f4178
                    else
                      0xd3badae65e6a68d095f4756cd5b5804a631c235129de8cfe9
                  else
                    if natLeBool 13 k' then
                      0x8ef80ada7e659c5ebe9753209e399a343bb01d3cbab61f31d
                    else
                      0x5f0622da14ad1771f1c4b0071e1eb3e44632176a00b9bc0ab
                else
                  if natLeBool 10 k' then
                    if natLeBool 11 k' then
                      0x3dfc28a21da36773c616694cadef8edad6b34ac8ae96e241e
                    else
                      0x2787ea837a60905368f9c26c419d47a0e839a47c16d44f631
                  else
                    if natLeBool 9 k' then
                      0x188561ae55e4339f6f8820d8dfa42b08d75f9002ae92f514c
                    else
                      0xeb004675fbe3635b51126cbdecc600ad1eb070f271e98718
              else
                if natLeBool 4 k' then
                  if natLeBool 6 k' then
                    if natLeBool 7 k' then
                      0x867cd611f2efaa4e21cc33694813ec152bcecc253da09b52
                    else
                      0x48535f0d88060e29d85aa78b3aa21a1e8f4fd5c5415daa63
                  else
                    if natLeBool 5 k' then
                      0x23882ec93f915336d1787d6b3e8f2d90f93d427f3ca3d966
                    else
                      0xf1a7096b2946b890cae74d0c1dd1adce00f6bdebf598f0b
                else
                  if natLeBool 2 k' then
                    if natLeBool 3 k' then
                      0x4e94d17996d5e97107e6e8219d20c5969a755a7ebb7f27f
                    else
                      0xdc34e61fffc65aa64a02e82d1ba1531172fb8ea0e1b0ce
                  else
                    if natLeBool 1 k' then
                      0x647741631f932d36e6ab23f6af532249da585ab2cbce7
                    else
                      0x3b8bcf7671cfdcdedfbc919f26c0cadbf1152152e03
            else 0
          else
            if natLeBool (k' + 1) 17 then
              if natLeBool 8 k' then
                if natLeBool 12 k' then
                  if natLeBool 14 k' then
                    if natLeBool 15 k' then
                      if natLeBool 16 k' then
                        0x9a4c99235343451baac623afd7ab15fae081cba4d5cf085
                      else
                        0x6ada96f0c0715f22314c530e38470edd54f7a79fc1004ef
                    else
                      0x4922d1ec6e0ec77c9d04561622a4381e4cd31b9aa01e3cd
                  else
                    if natLeBool 13 k' then
                      0x31629d812decba1d9ba28baee10cfd88cf7d8f13ca2307d
                    else
                      0x20d30425d6c9b2a0d8329445e3ba71c1f2018a16916e507
                else
                  if natLeBool 10 k' then
                    if natLeBool 11 k' then
                      0x156974c19e0ddcc4dc883bbdc86b68e0989f644612e5104
                    else
                      0xda7dce0f135f59f4f7511154645c42fb5742d0e0316e0e
                  else
                    if natLeBool 9 k' then
                      0x878871ad3f54070ea6894ea322f5868b9a15c0bc157d8c
                    else
                      0x512eea21c709a80810161586a8011fd82dfea2b6eb47ce
              else
                if natLeBool 4 k' then
                  if natLeBool 6 k' then
                    if natLeBool 7 k' then
                      0x2e7613fddab53b06fbd9a519a90e3ef4e60488350057e4
                    else
                      0x18fcaf92e4c2743625addbf94861db884696eb1fd3e9d4
                  else
                    if natLeBool 5 k' then
                      0xc46ad1843a582bde56766236985e59f81a16878f8a216
                    else
                      0x537e85ae6907cd183a066794097010166268310b5273a
                else
                  if natLeBool 2 k' then
                    if natLeBool 3 k' then
                      0x1b274297802fe40952e25228c4a74edac0db5bd0ac80b
                    else
                      0x4c1ac0f4048fa7af37cda370aead9c6285b46f557154
                  else
                    if natLeBool 1 k' then
                      0x22b8afea9cf2daa374e8716cd3a00a084d163bece0b
                    else
                      0x1491d2e67bde7056daa43032f87c5e32aa91940b7
            else 0
        else
          if natLeBool (k' + 1) 17 then
            if natLeBool 8 k' then
              if natLeBool 12 k' then
                if natLeBool 14 k' then
                  if natLeBool 15 k' then
                    if natLeBool 16 k' then
                      0x355175d2e83b97f6303c625c9e62884a71f694a477944
                    else
                      0x24edfc09c39b76b87efd8e2246aa301b4180b5fda00f1
                  else
                    0x1947e6dac1c46846b73555670375c447e17e960320703
                else
                  if natLeBool 13 k' then
                    0x1112f6ff3b64bf3d66980b119d0beed2e83517ffe5c73
                  else
                    0xb59c2f7a0a6cd965f766f5a2303baab072b89ff6e6da
              else
                if natLeBool 10 k' then
                  if natLeBool 11 k' then
                    0x767e1677c2e43fa2a8c4067aa3dc6436ecccbd234efe
                  else
                    0x4b964678ec8ed73e32e44190c0a580e0a71ff899ae89
                else
                  if natLeBool 9 k' then
                    0x2ee6326aca6d5637342121bd624fba333b2d34782a8d
                  else
                    0x1c19a1f08256cc1f6ad6e946395a777985d9f4c0d13e
            else
              if natLeBool 4 k' then
                if natLeBool 6 k' then
                  if natLeBool 7 k' then
                    0x1016417694a94bb5b76f8e1b5ad3c0661f9b821c6c6c
                  else
                    0x8a7aef3d958593010d900420088f1fba51dbf59846b
                else
                  if natLeBool 5 k' then
                    0x4411bb3886251a719aba2f1f2397d3d18643dbef977
                  else
                    0x1cf4c703e82fc56102fe7f3265b06c0492ce4774c88
              else
                if natLeBool 2 k' then
                  if natLeBool 3 k' then
                    0x96d9c8fe668e2c96c5961ccbbcbc161eef7d9954bd
                  else
                    0x1a7d8fcf3b24cf6734988e5a1526b36ed9c095c8e4
                else
                  if natLeBool 1 k' then
                    0xc17b9c674fd2c1c2f45ad5d2e797ebe40fa70036
                  else
                    0x71be0ae333d77644025b7132fb2b82406b542e
          else 0
      else
        if natLeBool 1 b then
          if natLeBool 2 b then
            if natLeBool (k' + 1) 17 then
              if natLeBool 8 k' then
                if natLeBool 12 k' then
                  if natLeBool 14 k' then
                    if natLeBool 15 k' then
                      if natLeBool 16 k' then
                        0x1284beb4b1fa81c8724a85bb08e3bdacbc1fc753e15
                      else
                        0xcd47ceb18c6cfbd6eb675140c22d510b2e7e6d152d
                    else
                      0x8c91dc762a14c68a553138e3fbd1bfdd04f0e6fd21
                  else
                    if natLeBool 13 k' then
                      0x5ef774d41b7d1beee0de4089dc860c3affd916e8bf
                    else
                      0x3f2734da8cbd7d9a0333ef06a960f9a0234cf44ee6
                else
                  if natLeBool 10 k' then
                    if natLeBool 11 k' then
                      0x29380ae7d9bf5fcbf023cf3123a525ca77bf02ca10
                    else
                      0x1a4db6d5de0c9489f314dd3e0fe5a34475a8ddd622
                  else
                    if natLeBool 9 k' then
                      0x1053bd7cc0db8083931182a19f11dd0ec7256efcad
                    else
                      0x9c97544fa87abf1aabb71cb0c3ed20a8bfe41024f
              else
                if natLeBool 4 k' then
                  if natLeBool 6 k' then
                    if natLeBool 7 k' then
                      0x59b11ceb262aaeeb3d0164cd91f839e3b1b47fe0b
                    else
                      0x3048c472c68259267aa59ff9ebcd82dab4dcc3994
                  else
                    if natLeBool 5 k' then
                      0x17c0508f1c1511da3fcc73ec48e33a54ee265185a
                    else
                      0xa1d100d9c46a0578b9d1fc347bc2410f0758d845
                else
                  if natLeBool 2 k' then
                    if natLeBool 3 k' then
                      0x34c45e2839efffd9cd605c175615c14d9e802c48
                    else
                      0x94adee19c348d244d0ae7c92842a044c6ee9976
                  else
                    if natLeBool 1 k' then
                      0x43ef0404ad3b5da9e571f84a6d41e7b3388f17
                    else
                      0x2798d7c5cc4e68ebda2302b39601c05e2e51
            else 0
          else
            if natLeBool (k' + 1) 17 then
              if natLeBool 8 k' then
                if natLeBool 12 k' then
                  if natLeBool 14 k' then
                    if natLeBool 15 k' then
                      if natLeBool 16 k' then
                        0x6847fdc135165af2f00f08659d9b1e9f282521f0
                      else
                        0x480a61211b8bbbd560318f5883c2758f8971afb3
                    else
                      0x313057619a788ef861934ce3cd4bbd94b88a6b87
                  else
                    if natLeBool 13 k' then
                      0x2122830ef4c6023d19fb40f566e3edacbacbdc1c
                    else
                      0x15f86dba20cb65914896cd0f8f4fa0724f7c7332
                else
                  if natLeBool 10 k' then
                    if natLeBool 11 k' then
                      0xe4c22a71d5fb99cdd94b63f472ccf78ad9f0030
                    else
                      0x918b459dd5ad5b7aba827f82adada0dff121b17
                  else
                    if natLeBool 9 k' then
                      0x5a10f81031935fd4d7390bee11b864a8e142343
                    else
                      0x35d1adb21ae9166825eafc97ab6643f63b73919
              else
                if natLeBool 4 k' then
                  if natLeBool 6 k' then
                    if natLeBool 7 k' then
                      0x1eb9ccea664131b7254584f74591de3f0ea011b
                    else
                      0x107bcbaea49407f59d7af3e07991fd1567f34b5
                  else
                    if natLeBool 5 k' then
                      0x813ddb33c1a3dc544dbf5bbcafb5f79178b1f1
                    else
                      0x36c866c8f612f815d89beede1e5e26109440ed
                else
                  if natLeBool 2 k' then
                    if natLeBool 3 k' then
                      0x11bbf70481f6000975da77e429b28212d54a5d
                    else
                      0x309123f6f5ff5e4ef13c35087c1e911f5fb25
                  else
                    if natLeBool 1 k' then
                      0x9a9794574453a157bf1de5b9a8278e00611
                    else
                      0x0
            else 0
        else
          if natLeBool (k' + 1) 17 then
            if natLeBool 8 k' then
              if natLeBool 12 k' then
                if natLeBool 14 k' then
                  if natLeBool 15 k' then
                    if natLeBool 16 k' then
                      0x224fee549c7c6fb6e9eefda9a95c68538d16ae
                    else
                      0x1796728f23a8fd0d75d1db2ffe693fa00dfc81
                  else
                    0x10047e08021b650f0b3b3160e78f5f1872f1cc
                else
                  if natLeBool 13 k' then
                    0xab93569f54c7fef00d7824f479e9473d6d072
                  else
                    0x70f7eb8e710609a80b56c4526766a1a35c114
              else
                if natLeBool 10 k' then
                  if natLeBool 11 k' then
                    0x48eba7ae742d0232291ce263b2b933176dd33
                  else
                    0x2df44f83c036442c175d1107deaa28df016fb
                else
                  if natLeBool 9 k' then
                    0x1c1d63e8c628041c8ba1842dfe5c858b8c405
                  else
                    0x1090ea81207d238a67808328c277c9874bf8f
            else
              if natLeBool 4 k' then
                if natLeBool 6 k' then
                  if natLeBool 7 k' then
                    0x94a808d4a68acb0aaf819f9ae1d0385f86ea
                  else
                    0x4de43676b3bf0ab246ae0c6620ac770c3d15
                else
                  if natLeBool 5 k' then
                    0x24ea97f426ecb034e7e209748d97f41fa397
                  else
                    0xed952e5ccb7b94ae0b2702608ff07919439
              else
                if natLeBool 2 k' then
                  if natLeBool 3 k' then
                    0x45b812aa0278d19eaf905b3d729589ed0dd
                  else
                    0x94224a3db0ca3d6573a5061efdae2780a3
                else
                  if natLeBool 1 k' then
                    0x1619bd9c1b7bf9495bba05f7cf50eee15
                  else
                    0x0
          else 0
  else 0

theorem seed_ok_16_16 :
    ((List.range (16 + 1)).all fun k' =>
      natLeBool (Uniform2754.ChainGuard.seed k' (16 - k')) (valT_16_16 11 k')) = true := by
  decide +kernel

theorem blk0_ok_16_16 :
    checkBlockStep fullLow 16 16 0 (valT_16_16 0) (valT_16_16 1) = true := by
  decide +kernel

theorem blk1_ok_16_16 :
    checkBlockStep fullLow 16 16 1 (valT_16_16 1) (valT_16_16 2) = true := by
  decide +kernel

theorem blk2_ok_16_16 :
    checkBlockStep fullLow 16 16 2 (valT_16_16 2) (valT_16_16 3) = true := by
  decide +kernel

theorem blk3_ok_16_16 :
    checkBlockStep fullLow 16 16 3 (valT_16_16 3) (valT_16_16 4) = true := by
  decide +kernel

theorem blk4_ok_16_16 :
    checkBlockStep fullLow 16 16 4 (valT_16_16 4) (valT_16_16 5) = true := by
  decide +kernel

theorem blk5_ok_16_16 :
    checkBlockStep fullLow 16 16 5 (valT_16_16 5) (valT_16_16 6) = true := by
  decide +kernel

theorem blk6_ok_16_16 :
    checkBlockStep fullLow 16 16 6 (valT_16_16 6) (valT_16_16 7) = true := by
  decide +kernel

theorem blk7_ok_16_16 :
    checkBlockStep fullLow 16 16 7 (valT_16_16 7) (valT_16_16 8) = true := by
  decide +kernel

theorem blk8_ok_16_16 :
    checkBlockStep fullLow 16 16 8 (valT_16_16 8) (valT_16_16 9) = true := by
  decide +kernel

theorem blk9_ok_16_16 :
    checkBlockStep fullLow 16 16 9 (valT_16_16 9) (valT_16_16 10) = true := by
  decide +kernel

theorem blk10_ok_16_16 :
    checkBlockStep fullLow 16 16 10 (valT_16_16 10) (valT_16_16 11) = true := by
  decide +kernel

theorem blk_all_ok_16_16 (b : ℕ) (hb : b < 11) :
    checkBlockStep fullLow 16 16 b (valT_16_16 b) (valT_16_16 (b + 1)) = true := by
  interval_cases b
  · exact blk0_ok_16_16
  · exact blk1_ok_16_16
  · exact blk2_ok_16_16
  · exact blk3_ok_16_16
  · exact blk4_ok_16_16
  · exact blk5_ok_16_16
  · exact blk6_ok_16_16
  · exact blk7_ok_16_16
  · exact blk8_ok_16_16
  · exact blk9_ok_16_16
  · exact blk10_ok_16_16

theorem root_ok_16_16 :
    ((List.range (16 + 1)).all fun k' =>
      if natLeBool 9 k' then natLeBool (valT_16_16 0 k') (Cell16_16.scalar0_16_16 k') else true) = true := by
  decide +kernel

theorem rad_ok_16_16 :
    checkCellRadii fullLow 16 16 valT_16_16 Cell16_16.rad16_16 = true := by
  decide +kernel

/-- Complete backward scalar certificate for Product cell `(16, 16)`. -/
theorem cellScalar_ok_16_16 :
    checkCellScalar fullLow 16 16 valT_16_16 Cell16_16.scalar0_16_16 Cell16_16.rad16_16 = true :=
  cellScalar_of_parts seed_ok_16_16 blk_all_ok_16_16 root_ok_16_16 rad_ok_16_16

noncomputable section

/-- Full-degree `Spill.Radius` (`cut = 28`) against `Cell16_16.rad16_16` for Product cell `(16, 16)`. -/
theorem fullRadius_16_16 {b : ℕ} (hb : b < 11)
    (s : Fin 16 → Reentry.Paired.ChainHistory.Kind)
    (hk8 : Uniform2754.Small.size s .center ≤ 8) :
    Reentry.ChainBins.Spill.Radius 16 b s (111 / 100)
      (fun i => (valT_16_16 (b + 1) i : ℚ) / (2 ^ 244 : ℚ))
      (fun m => (Cell16_16.rad16_16 b (Uniform2754.Small.size s .center) m : ℚ) / (2 ^ 244 : ℚ)) 28 :=
  fullRadius_of_cellScalar fullLow_template_le (by norm_num : 16 ≤ 28)
    cellScalar_ok_16_16 hb s hk8

/-- Status-(a) `ScalarRootBound` for Product cell `(16, 16)` (`k = 0`, `i = 15`). -/
theorem scalarRootBound_16_16 :
    CellCommon.ScalarRootBound (0 : Fin 3)
      (fun j : Fin 16 => nuLawProd (0 : Fin 3) 16 (j.val + 1))
      (fun _ => Reentry.ZProd (0 : Fin 3) 16)
      Cell16_16.L16_16 :=
  scalarRootBound_of_cellScalar (k := (0 : Fin 3)) (Or.inl rfl)
    (by norm_num : 16 ≤ 28) Cell16_16.V16_16 fullLow_template_le
    (cellScalar_ok_16_16 :
      checkCellScalar fullLow 16 (Event.width (0 : Fin 3))
        valT_16_16 Cell16_16.scalar0_16_16 Cell16_16.rad16_16 = true)

end

#print axioms seed_ok_16_16
#print axioms blk0_ok_16_16
#print axioms blk1_ok_16_16
#print axioms blk2_ok_16_16
#print axioms blk3_ok_16_16
#print axioms blk4_ok_16_16
#print axioms blk5_ok_16_16
#print axioms blk6_ok_16_16
#print axioms blk7_ok_16_16
#print axioms blk8_ok_16_16
#print axioms blk9_ok_16_16
#print axioms blk10_ok_16_16
#print axioms blk_all_ok_16_16
#print axioms root_ok_16_16
#print axioms rad_ok_16_16
#print axioms cellScalar_ok_16_16
#print axioms fullRadius_16_16
#print axioms scalarRootBound_16_16
end Uniform2754.ChainDetailed.Product
